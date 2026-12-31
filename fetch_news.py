#!/usr/bin/env python3
"""
Global News Aggregator Fetcher (Python Standard Library Only)
- Fetches Google News RSS per whitelisted outlet
- Sorts all parsed RSS items by newest first before slicing
- Deduplicates by normalized title & URL, merges with existing news.json (7-day retention)
- Translates only untranslated titles (Google Translate unofficial API + MyMemory fallback)
- Lightweight OGP thumbnail enrichment (skips Google logo placeholders)
"""

import email.utils
import hashlib
import html
import json
import os
import re
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone

SOURCES_FILE = "sources.json"
OUTPUT_FILE = "news.json"

RETENTION_DAYS = 7
MAX_PER_SOURCE_FETCH = 35
MAX_PER_SOURCE_KEEP = 100
MAX_TOTAL_ITEMS = 1200

RSS_INTERVAL_SEC = 0.8
TRANSLATE_INTERVAL_SEC = 0.35
MAX_TRANSLATE_PER_RUN = 120
MAX_OGP_PER_RUN = 25
REQUEST_TIMEOUT_SEC = 12
OGP_TIMEOUT_SEC = 4

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/124.0.0.0 Safari/537.36"
)

BLOCKED_THUMB_HOSTS = (
    "news.google.com",
    "lh3.googleusercontent.com",
    "gstatic.com",
    "google.com",
)


def http_get_bytes(url, timeout=REQUEST_TIMEOUT_SEC, retries=3, max_bytes=None):
    """429/5xx対応の指数バックオフ付きHTTP GET"""
    headers = {
        "User-Agent": USER_AGENT,
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9,ja;q=0.8",
    }
    last_err = None
    for attempt in range(retries):
        req = urllib.request.Request(url, headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                final_url = resp.geturl()
                data = resp.read(max_bytes) if max_bytes else resp.read()
                return data, final_url
        except urllib.error.HTTPError as e:
            last_err = e
            if e.code in (429, 500, 502, 503, 504) and attempt < retries - 1:
                wait = (2 ** (attempt + 1)) + 0.5
                print(f"  [Retry {attempt + 1}] HTTP {e.code} -> wait {wait:.1f}s")
                time.sleep(wait)
                continue
            break
        except (urllib.error.URLError, TimeoutError, OSError) as e:
            last_err = e
            if attempt < retries - 1:
                wait = 1.5 * (attempt + 1)
                time.sleep(wait)
                continue
            break
    return None, str(last_err)


def parse_pubdate(date_str):
    """RSS pubDate / ISO形式をUTC datetimeへ変換"""
    if not date_str:
        return None
    try:
        dt = email.utils.parsedate_to_datetime(date_str)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc)
    except Exception:
        pass
    try:
        s = date_str.replace("Z", "+00:00")
        dt = datetime.fromisoformat(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc)
    except Exception:
        return None


def strip_source_suffix(title, source_name):
    """Googleニュース見出し末尾の ' - BBC News' 等を除去"""
    if not title:
        return ""
    cleaned = html.unescape(title).strip()
    for sep in (" - ", " | ", " — "):
        if sep in cleaned:
            head, tail = cleaned.rsplit(sep, 1)
            tail_l = tail.strip().lower()
            src_l = source_name.lower()
            if len(tail.strip()) <= 35 and (
                tail_l in src_l
                or src_l.split()[0] in tail_l
                or any(
                    k in tail_l
                    for k in (
                        "news",
                        "times",
                        "post",
                        "guardian",
                        "bbc",
                        "cnn",
                        "cnbc",
                        "npr",
                        "dw",
                        "cna",
                        "nikkei",
                        "jazeera",
                        "yonhap",
                        "taiwan",
                        "france",
                    )
                )
            ):
                if len(head.strip()) >= 12:
                    cleaned = head.strip()
                    break
    return re.sub(r"\s+", " ", cleaned).strip()


def normalize_title(title):
    """重複除去用の正規化タイトル"""
    t = unicodedata.normalize("NFKC", title or "").lower()
    t = re.sub(r"['\"`’‘“”]", "", t)
    t = re.sub(r"[^a-z0-9\u3040-\u30ff\u4e00-\u9fff]+", "", t)
    return t


def host_matches_whitelist(url_str, domains):
    """URLホスト名がホワイトリストドメインに一致するか確認"""
    if not url_str:
        return False
    try:
        host = urllib.parse.urlparse(url_str).hostname or ""
        host = host.lower().removeprefix("www.")
        for d in domains:
            d_clean = d.lower().removeprefix("www.")
            if host == d_clean or host.endswith("." + d_clean):
                return True
    except Exception:
        return False
    return False


def is_valid_thumbnail(img_url):
    if not img_url or not img_url.startswith(("http://", "https://")):
        return False
    try:
        host = (urllib.parse.urlparse(img_url).hostname or "").lower()
        for blocked in BLOCKED_THUMB_HOSTS:
            if host == blocked or host.endswith("." + blocked):
                return False
    except Exception:
        return False
    return True


def extract_rss_thumbnail(item_el):
    """RSS item内の media:content / media:thumbnail / enclosure / description から画像抽出"""
    for child in item_el:
        tag = child.tag.lower()
        if tag.endswith("content") or tag.endswith("thumbnail") or tag.endswith("enclosure"):
            url = child.attrib.get("url", "").strip()
            if is_valid_thumbnail(url):
                return url
    desc = item_el.findtext("description") or ""
    m = re.search(r'<img[^>]+src=["\']([^"\']+)["\']', desc, re.IGNORECASE)
    if m and is_valid_thumbnail(m.group(1)):
        return html.unescape(m.group(1))
    return ""


def fetch_ogp_thumbnail(url):
    """記事URLから軽量に og:image / twitter:image を取得（先頭64KBのみ）"""
    if not url or "news.google.com" in url:
        return ""
    data, final_url = http_get_bytes(url, timeout=OGP_TIMEOUT_SEC, retries=1, max_bytes=65536)
    if not data:
        return ""
    text = data.decode("utf-8", errors="ignore")
    patterns = [
        r'<meta[^>]+property=["\']og:image["\'][^>]+content=["\']([^"\']+)["\']',
        r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+property=["\']og:image["\']',
        r'<meta[^>]+name=["\']twitter:image["\'][^>]+content=["\']([^"\']+)["\']',
        r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+name=["\']twitter:image["\']',
    ]
    for pat in patterns:
        m = re.search(pat, text, re.IGNORECASE)
        if m:
            candidate = urllib.parse.urljoin(final_url, html.unescape(m.group(1).strip()))
            if is_valid_thumbnail(candidate):
                return candidate
    return ""


def looks_japanese(text):
    """すでに日本語主体のテキストか簡易判定"""
    if not text:
        return True
    jp_chars = len(re.findall(r"[\u3040-\u30ff\u4e00-\u9fff]", text))
    return jp_chars >= max(3, int(len(text) * 0.25))


def translate_google(text):
    """Google翻訳 非公式エンドポイント (client=gtx)"""
    params = urllib.parse.urlencode(
        {
            "client": "gtx",
            "sl": "auto",
            "tl": "ja",
            "dt": "t",
            "q": text,
        }
    )
    url = f"https://translate.googleapis.com/translate_a/single?{params}"
    data, _ = http_get_bytes(url, timeout=8, retries=2)
    if not data:
        return ""
    try:
        parsed = json.loads(data.decode("utf-8"))
        segments = parsed[0]
        translated = "".join(seg[0] for seg in segments if seg and seg[0])
        translated = translated.strip()
        if translated and translated.lower() != text.lower():
            return translated
    except Exception:
        return ""
    return ""


def translate_mymemory(text):
    """フォールバック用 MyMemory API"""
    params = urllib.parse.urlencode({"q": text[:450], "langpair": "en|ja"})
    url = f"https://api.mymemory.translated.net/get?{params}"
    data, _ = http_get_bytes(url, timeout=8, retries=1)
    if not data:
        return ""
    try:
        parsed = json.loads(data.decode("utf-8"))
        if parsed.get("responseStatus") != 200:
            return ""
        translated = (parsed.get("responseData", {}).get("translatedText") or "").strip()
        upper = translated.upper()
        if not translated or "MYMEMORY WARNING" in upper or "QUERY LENGTH" in upper:
            return ""
        if translated.lower() != text.lower():
            return html.unescape(translated)
    except Exception:
        return ""
    return ""


def translate_title(text):
    """Google翻訳を優先し、失敗時にMyMemoryへフォールバック"""
    if not text or looks_japanese(text):
        return text
    ja = translate_google(text)
    if ja:
        return ja
    time.sleep(0.3)
    return translate_mymemory(text)


def fetch_source_articles(src, cutoff_dt):
    """1媒体分のGoogleニュースRSSを取得・検証・新着順ソート"""
    q = urllib.parse.quote(src["query"])
    hl = src.get("hl", "en-US")
    gl = src.get("gl", "US")
    ceid = src.get("ceid", "US:en")
    rss_url = f"https://news.google.com/rss/search?q={q}&hl={hl}&gl={gl}&ceid={ceid}"

    data, err = http_get_bytes(rss_url, timeout=REQUEST_TIMEOUT_SEC, retries=3)
    if not data:
        print(f"  [WARN] Failed to fetch {src['name']}: {err}")
        return []

    try:
        root = ET.fromstring(data)
    except ET.ParseError as e:
        print(f"  [WARN] XML parse error for {src['name']}: {e}")
        return []

    domains = src.get("domains", [])
    parsed_items = []

    for item in root.findall("./channel/item"):
        raw_title = item.findtext("title") or ""
        link = (item.findtext("link") or "").strip()
        pub_str = item.findtext("pubDate") or ""
        pub_dt = parse_pubdate(pub_str)

        if not raw_title or not link or not pub_dt:
            continue
        if pub_dt < cutoff_dt:
            continue

        source_el = item.find("source")
        source_url = source_el.attrib.get("url", "").strip() if source_el is not None else ""
        if domains:
            matched = host_matches_whitelist(source_url, domains) or host_matches_whitelist(link, domains)
            if not matched:
                continue

        clean_title = strip_source_suffix(raw_title, src["name"])
        if len(clean_title) < 8:
            continue

        thumb = extract_rss_thumbnail(item)
        item_id = hashlib.sha256(
            f"{src['id']}|{normalize_title(clean_title)}".encode("utf-8")
        ).hexdigest()[:16]

        parsed_items.append(
            {
                "id": item_id,
                "sourceId": src["id"],
                "sourceName": src["name"],
                "category": src["category"],
                "title": clean_title,
                "titleJa": "",
                "url": link,
                "publishedAt": pub_dt.strftime("%Y-%m-%dT%H:%M:%SZ"),
                "thumbnail": thumb,
                "ogpChecked": bool(thumb),
                "excludeFromAll": bool(src.get("excludeFromAll", False)),
            }
        )

    parsed_items.sort(key=lambda x: x["publishedAt"], reverse=True)
    return parsed_items[:MAX_PER_SOURCE_FETCH]


def load_existing_articles():
    if not os.path.exists(OUTPUT_FILE):
        return []
    try:
        with open(OUTPUT_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
            return data.get("articles", [])
    except Exception as e:
        print(f"[WARN] Could not read existing {OUTPUT_FILE}: {e}")
        return []


def main():
    with open(SOURCES_FILE, "r", encoding="utf-8") as f:
        config = json.load(f)

    categories = config.get("categories", [])
    sources = config.get("sources", [])
    source_map = {s["id"]: s for s in sources}

    now_utc = datetime.now(timezone.utc)
    cutoff_dt = now_utc - timedelta(days=RETENTION_DAYS)

    existing_articles = load_existing_articles()
    merged_by_key = {}
    url_cache = {}

    for art in existing_articles:
        pub_dt = parse_pubdate(art.get("publishedAt", ""))
        if not pub_dt or pub_dt < cutoff_dt:
            continue
        sid = art.get("sourceId", "")
        if sid not in source_map:
            continue
        src_cfg = source_map[sid]
        art["sourceName"] = src_cfg["name"]
        art["category"] = src_cfg["category"]
        art["excludeFromAll"] = bool(src_cfg.get("excludeFromAll", False))

        norm_key = normalize_title(art.get("title", ""))
        if not norm_key:
            continue
        merged_by_key[norm_key] = art
        if art.get("url"):
            url_cache[art["url"]] = art

    print(f"[INFO] Loaded {len(merged_by_key)} retained articles from {OUTPUT_FILE}")

    new_count = 0
    for idx, src in enumerate(sources):
        print(f"[{idx + 1}/{len(sources)}] Fetching {src['name']}...")
        items = fetch_source_articles(src, cutoff_dt)
        print(f"  -> {len(items)} valid items")

        for item in items:
            norm_key = normalize_title(item["title"])
            if not norm_key:
                continue

            existing = merged_by_key.get(norm_key) or url_cache.get(item["url"])
            if existing:
                if not existing.get("thumbnail") and item.get("thumbnail"):
                    existing["thumbnail"] = item["thumbnail"]
                    existing["ogpChecked"] = True
                continue

            merged_by_key[norm_key] = item
            url_cache[item["url"]] = item
            new_count += 1

        if idx < len(sources) - 1:
            time.sleep(RSS_INTERVAL_SEC)

    print(f"[INFO] Newly added articles: {new_count}")

    all_articles = list(merged_by_key.values())
    all_articles.sort(key=lambda x: x["publishedAt"], reverse=True)

    per_source_counts = {}
    filtered = []
    for art in all_articles:
        sid = art["sourceId"]
        c = per_source_counts.get(sid, 0)
        if c >= MAX_PER_SOURCE_KEEP:
            continue
        per_source_counts[sid] = c + 1
        filtered.append(art)
        if len(filtered) >= MAX_TOTAL_ITEMS:
            break

    translated_now = 0
    for art in filtered:
        if translated_now >= MAX_TRANSLATE_PER_RUN:
            break
        if art.get("titleJa"):
            continue
        ja = translate_title(art["title"])
        if ja:
            art["titleJa"] = ja
            translated_now += 1
        time.sleep(TRANSLATE_INTERVAL_SEC)

    print(f"[INFO] Translated {translated_now} articles in this run")

    ogp_checked_now = 0
    for art in filtered:
        if ogp_checked_now >= MAX_OGP_PER_RUN:
            break
        if art.get("thumbnail") or art.get("ogpChecked"):
            continue
        if "news.google.com" in art.get("url", ""):
            art["ogpChecked"] = True
            continue
        thumb = fetch_ogp_thumbnail(art["url"])
        if thumb:
            art["thumbnail"] = thumb
        art["ogpChecked"] = True
        ogp_checked_now += 1
        time.sleep(0.25)

    output = {
        "updatedAt": now_utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "categories": categories,
        "sources": [
            {
                "id": s["id"],
                "name": s["name"],
                "category": s["category"],
                "color": s.get("color", "#64748b"),
                "excludeFromAll": bool(s.get("excludeFromAll", False)),
            }
            for s in sources
        ],
        "articles": filtered,
    }

    with open(OUTPUT_FILE, "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, separators=(",", ":"))

    untranslated = sum(1 for a in filtered if not a.get("titleJa"))
    print(f"[DONE] Saved {len(filtered)} articles ({untranslated} pending translation)")


if __name__ == "__main__":
    main()
