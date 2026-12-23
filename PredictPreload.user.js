// ==UserScript==
// @name         预测预载·五环版 PredictPreload
// @namespace    hark.predict-preload
// @version      0.11.1
// @license      MIT
// @updateURL    https://raw.githubusercontent.com/hehky/PredictPreload/main/PredictPreload.user.js
// @downloadURL  https://raw.githubusercontent.com/hehky/PredictPreload/main/PredictPreload.user.js
// @supportURL   https://github.com/hehky/PredictPreload/issues
// @description  链接当向量，套五环。v0.9 内部结构模块（默认关）。v0.9.6 短端点补连字符与两词按钮。v0.9.7 修 refreshGeo/结构分页/跨轮限额/幂等。v0.9.8 候选集保留全集并标 ok/why、标题式动作端点不再放行、多分页/剧集高亮按正文优先页码匹配。v0.9.9 bfcache 返回重置本页状态。v0.10.0 菜单 18→8。v0.10.1 导出恢复 rel/why/bright，菜单显示开关状态。v0.10.2 低风险批：scroll 不占 L1 预算/汇总记账/防重复记胜，nav 降权，转移乘子封顶 1.25，ban 下载与认证路径，剥追踪参数，cold miss 只学 Top-1。v0.11.0 三天日志批：scroll 单页上限 24→8+站点熔断+停滚 450ms，struct active-sibling 只认剧集/章节/数字序列、rel-next/分页下一页滚过半页才发，flow 激活（每次点击建条目、bright 分母封顶 10、cold 按候选判且 hasFlow 时配额 2），ban /edit/ 子路径与 topic_ad=1，settle 合并一次写库，cold 命中记 mode=cold 不再漏进 flow。v0.11.1 日志批二：cold 站点熔断带锁存（累计≥30 且精度<8% 触发，7 天冷却内只放行 sim≥0.5，被挡记 coldfuse 汇总行）、同路径模板 cold 每页限额 2、struct 候选剥 seed/_ 随机参数且点击按清洗后 URL 记 hit。
// @match        *://*/*
// @exclude      *://*.alipay.com/*
// @exclude      *://*.paypal.com/*
// @exclude      *://*.95516.com/*
// @exclude      *://*.unionpay.com/*
// @exclude      *://*.icbc.com.cn/*
// @exclude      *://*.ccb.com/*
// @exclude      *://*.abchina.com/*
// @exclude      *://*.boc.cn/*
// @exclude      *://*.bankcomm.com/*
// @exclude      *://*.cmbchina.com/*
// @exclude      *://*.psbc.com/*
// @exclude      *://*.gov.cn/*
// @run-at       document-idle
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_registerMenuCommand
// @grant        unsafeWindow
// @grant        window.onurlchange
// @noframes
// ==/UserScript==

(function () {
    'use strict';
    if (typeof window !== 'undefined' && window.__pp) return;
    // v0.8.10+ 运行时兜底：明确的银行/支付/政务/邮箱站点不跑（不用 *bank* 泛匹配，避免误伤 wordbank 等）
    if (typeof location !== 'undefined' && /(^|\.)(?:alipay|paypal|unionpay|95516|icbc|ccb|abchina|boc|bankcomm|cmbchina|psbc|stripe|wise|mail|gmail|webmail|outlook)\.|\.gov(\.[a-z]{2})?$/i.test(location.hostname)) return;

    /* =====================================================================
     * 向量：一个链接 = [来源页, 区域, 路径型, 文字, 位次]，顺序敏感
     *   from   当前页的路径型（在哪类页面上点的）
     *   region nav/header/main/article/aside/footer/list…
     *   pat    目标网址路径型（数字/哈希段→:id，查询只留参数名）
     *   words  链接文字词元（英文词＋中文二字组）
     *   rank   该链接在同区域中的位次段（前3/前10/更后）
     * 锚点 = 精确网址（命中用独立乘子 ×1.25，不与 sim 混加）
     * ===================================================================== */
    var DIMS = ['from', 'region', 'pat', 'words', 'rank'];

    var CFG = {
        KEY: '__pp5_v2',              // 学习库按站分键：KEY::<host>
        LOGKEY: '__pp5_v2_log',       // 反馈日志：所有站汇总到同一个键
        LASTKEY: '__pp5_v2_log_last', // 上次导出的快照，下载失败可恢复
        SITESKEY: '__pp5_v2_sites',   // 已登记站点清单（用于备份遍历）
        LOG_MAX: 2000,
        HALF_LIFE_DAYS: 7,
        MAX_ENTRIES: 200,
        LIGHT_MIN: 0.45,              // L2：相似度低于此不亮灯
        PRERENDER_MAX: 2,
        PREFETCH_MAX: 5,
        EXPLORE_N: 5,                 // 前 5 次 +0.2 探索
        LR: 0.08,                     // 自学习：维度权重学习率
        TAP_MAX: 12,                  // L1 触摸兜底最多预取几条，不占模型名额
        PENDING_TTL_MS: 30000,        // 切后台挂起超此时长，下次回来/打开时才判落空
        // L3 否决（硬核）：区分 URL 端点与短按钮文本，避免误杀技术文章/博客标题
        // v0.9.5 两级边界：BAN_URL 严格（只认 / ? & = 为界，整条路径+查询都查）；
        // BAN_WIDE 宽界（任意非字母为界），只用于“短端点”：末段词元≤2，或代码风格（带扩展名/驼峰/下划线小写）且≤3
        BAN_URL: /(?:^|[\/?&=])(?:logout|log-out|signout|sign-out|signoff|delete|remove|unsubscribe|subscribe|cart|checkout|pay|buy|order|download|like|unlike|follow|unfollow|vote|upvote|downvote|star|unstar|fav|favorite|bookmark|markread|mark-read|read-all|checkin|sign-in-daily|confirm|approve|reject|accept|decline|cancel|exit|reset|clear|join|leave|claim|verify)(?:$|[\/?&=])|token=|action=/i,
        BAN_WIDE: /(?:^|[^a-z])(?:logout|log-out|signout|sign-out|signoff|delete|remove|unsubscribe|subscribe|cart|checkout|pay|buy|order|download|like|unlike|follow|unfollow|vote|upvote|downvote|star|unstar|fav|favorite|bookmark|markread|mark-read|read-all|checkin|sign-in-daily|confirm|approve|reject|accept|decline|cancel|exit|reset|clear|join|leave|claim|verify)(?:[^a-z]|$)/i,
        BAN_TEXT: /^(?:退出(?:登录)?|注销|删除|取消(?:订单|关注)?|去?支付|立即?购买|提交订单|下载|点赞|赞|关注|取消关注|投票|收藏|签到|全部已读|标记已读|确认|同意|拒绝|重置|清空|加入|离开|领取|验证|加入购物车|移除购物车|查看购物车|删除账户|注销账户|sign\s*out|add\s*to\s*cart|remove\s*from\s*cart|view\s*cart|delete\s+account|close\s+account|log\s*out|delete|remove|unsubscribe|subscribe|follow|unfollow|like|vote|upvote|star|mark\s*(?:all\s*)?(?:as\s*)?read|confirm|approve|reject|accept|decline|cancel|exit|reset|clear|join|leave|claim|verify|checkout|pay\s*now|buy\s*now)$/i,
        TICK_MS: 400,
        // 双模式
        FLOW_DAYS: 2,                 // 同一网址在不同的几天被点过 → 流程链接
        URL_MAX: 600,                 // 每站最多记多少个网址的点击日期
        SCROLL_IDLE_MS: 450,          // 滚动停下多久判定为“在看”
        SCROLL_PICK: 2,               // 滚动模式每次预取几条（低内存/慢网 1 条）
        SCROLL_MAX: 8,               // 滚动模式每页最多预取几条
        WORDS_CAP: 0.35,              // 文字维度权重上限（防止过拟合链接标题）
        ANCHOR_BOOST: 1.25,           // 精确 URL 命中时的独立加分乘子（不与 sim 混加）
        COLD_MIN: 0.32,               // 冷启动结构先验最低预取门槛
        HEATKEY: '__pp5_v2_heat',     // 点击热区登记，按站分键；只记录不参与预取
        CANDKEY: '__pp5_v2_cand',     // 候选集登记：点击时可见链接集+被点者，按站分键；只记录不参与预取
        CAND_MAX: 300,                // 候选集每站 FIFO 上限（事件条数）
        CAND_SCAN_MAX: 200,           // 可见集为空时的回退扫描上限，避免全页 3000 卡顿
        CTXKEY: '__pp5_v2_ctx',       // v0.7 情景层，按站分键
        CTX_WARM_DAYS: 7,             // 情景层先只记几天，之后才做 A/B 对照
        CTX_BROWSE: 0.6,              // 刷手机概率 ≥ 此值 → 中心挪到正中偏右中
        CTX_TASK: 0.4,                // ≤ 此值 → 用手机：正中、本页不整页渲染
        CTX_TIRED_MS: 5000,           // 费力下拉后多久内的返回/退出算“费力后行为”
        HOLD_WINDOW_MS: 30 * 60 * 1000, // 手性样本只看最近 30 分钟，减少换手滞后
        // 决策层：转移表 + 字节预算
        TRANSKEY: '__pp5_v2_trans',   // 来源路径型 → 目标路径型 转移计数（按站）
        PRICEKEY: '__pp5_v2_price',   // 目标路径型的实测字节/加载时间（按站）
        TRANS_MAX_FROM: 200,          // 每站最多记多少个来源路径型
        TRANS_MAX_TO: 50,             // 每个来源最多记多少个目标
        BUDGET_BYTES: 2 * 1024 * 1024, // 单页预载字节预算
        DEFAULT_BYTES: 300 * 1024,    // 未知页型的默认字节
        PREFETCH_COST: 0.3,           // prefetch 约占整页字节的 30%
        L1_RESERVE: 0.2,              // L1 兜底额外保留的预算比例（默认 20%）
        TRANS_HALF_LIFE_DAYS: 30,     // 转移表半衰期：旧习惯会淡化
        // 实验采集总开关（默认关，菜单可开启；关闭后退化为纯粹轻量预载器）
        ENABLE_HEAT: false,
        ENABLE_CAND: false,
        ENABLE_CTX: false,
        ENABLE_STRUCT: false,         // v0.9 通用结构模块（内部 provider，默认关）
        STRUCT_CONF_MIN: 0.6,         // 结构候选入围置信度
        STRUCT_GAMMA: 0.2,            // 结构先验乘子权重（预留）
        STRUCT_MAX_CAND: 200,         // 结构候选上限
        STRUCT_TTL_MS: 10000,         // 结构快照有效期
        DEBUG: false,                 // v0.8.7：默认不向页面暴露任何调试/行为接口
    };

    /* ---------------- 纯核心（无 DOM，可单测） ---------------- */
    var LN2 = Math.log(2);
    function dec(rec, t, hl) { return rec ? rec.s * Math.exp(-LN2 * (t - rec.t) / hl) : 0; }
    function add(rec, t, hl, x) { return { s: dec(rec, t, hl) + (x || 1), t: t }; }
    function copy(o) { var r = {}, k; for (k in o) r[k] = o[k]; return r; }
    var UID = 0;
    function uid() { return Date.now().toString(36) + '-' + (++UID).toString(36) + '-' + Math.random().toString(36).slice(2, 6); }
    function num(x) { return (typeof x === 'number' && isFinite(x)) ? x : 0; }
    function safeKey(k) { return k !== '__proto__' && k !== 'constructor' && k !== 'prototype'; }
    // 学习库只存“路径 + 参数名”，剥掉 sid/key 等查询值
    var TRACK_PARAMS = { sca_esv: 1, sxsrf: 1, fbs: 1, ved: 1, sion_id: 1, attack_key: 1, pp: 1, utm_source: 1, utm_medium: 1, utm_campaign: 1, utm_term: 1, utm_content: 1, fbclid: 1, gclid: 1 };
    function anchorKey(href) {
        try {
            var u = new URL(href, (typeof location !== 'undefined') ? location.href : undefined);
            var q = [];
            u.searchParams.forEach(function (v, k) { if (!TRACK_PARAMS[k.toLowerCase()]) q.push(k); });
            q.sort();
            return u.origin + u.pathname + (q.length ? '?' + q.join('&') : '');
        } catch (e) { return href; }
    }

    function pattern(u) {
        var segs = u.pathname.split('/').map(function (s) {
            if (!s) return s;
            if (/^\d+$/.test(s)) return ':id';                                  // 纯数字
            var ext = (s.match(/\.(?:html?|php|aspx?)$/i) || [''])[0];
            var core = ext ? s.slice(0, s.length - ext.length) : s;
            if (!core) return s;
            if (/^[0-9a-f]{8,}$/i.test(core.replace(/[-_.]/g, ''))) return ':id' + ext;   // 长哈希
            // 收紧：只把“明显像 ID”的段归一化，避免 web3 / page2 / h264 / v1-2 被吃掉
            if (/\d/.test(core) && /^[\w.-]+$/.test(core) && core.length >= 5) {
                var digits = (core.match(/\d/g) || []).length;
                var idLike = /^[A-Za-z]{1,4}\d[A-Za-z0-9]{2,}$/.test(core) ||   // BV1xx / abc12
                    /^[A-Za-z]{1,6}\d{2,}$/.test(core);                        // video123
                if (digits / core.length >= 0.4 || /\d{4,}/.test(core) || /[-_.]\d{2,}$/.test(core) || idLike) return ':id' + ext;
            }
            return s;
        });
        var q = [];
        u.searchParams.forEach(function (v, k) { if (!TRACK_PARAMS[k.toLowerCase()] && q.indexOf(k) < 0) q.push(k); });
        q.sort();
        return segs.join('/') + (q.length ? '?' + q.join('&') : '');
    }
    function words(text) {
        text = (text || '').replace(/\s+/g, ' ').trim().slice(0, 40).toLowerCase();
        var out = text.match(/[a-z]{2,}/g) || [];
        var cjk = text.replace(/[^\u4e00-\u9fff]/g, '');
        for (var i = 0; i + 1 < cjk.length; i++) out.push(cjk.substr(i, 2));
        if (cjk.length === 1) out.push(cjk);
        return out.filter(function (w, i, a) { return a.indexOf(w) === i; }).slice(0, 12);
    }
    function rankBand(i) { return i < 3 ? 'top3' : i < 10 ? 'top10' : 'later'; }
    function vecKey(v) { return [v.from, v.region, v.pat, v.rank].join(' ▸ '); }
    function jacc(a, b) {
        if (!a.length && !b.length) return 1;
        var hit = 0;
        a.forEach(function (x) { if (b.indexOf(x) >= 0) hit++; });
        return hit / (a.length + b.length - hit);
    }
    function dimSim(a, b) {
        return {
            from: a.from === b.from ? 1 : 0,
            region: a.region === b.region ? 1 : 0,
            pat: a.pat === b.pat ? 1 : (a.pat.split('/')[1] === b.pat.split('/')[1] ? 0.4 : 0),
            words: jacc(a.words, b.words),
            rank: a.rank === b.rank ? 1 : 0,
        };
    }
    function weighted(ds, W) {
        var s = 0, z = 0;
        DIMS.forEach(function (d) { s += W[d] * ds[d]; z += W[d]; });
        return s / z;
    }

    function Brain(db, now, hl) {
        db.W = db.W || { from: 0.15, region: 0.15, pat: 0.4, words: 0.2, rank: 0.1 };
        db.E = db.E || {};                 // 库：key → 条目
        db.pages = db.pages || null;       // 打开过的页数（衰减）
        db.th = db.th || { prerender: 0.35, prefetch: 0.12 };
        db.hist = db.hist || { hit: 0, miss: 0 };
        db.U = db.U || {};                 // 网址 → 被点过的日期（最多记 FLOW_DAYS 个不同日）
        db.S = db.S || { pre: 0, hit: 0, click: 0 };   // 滚动模式统计
        db.C = db.C || { n: 0, hit: 0, fuseUntil: 0, blk: 0 };   // v0.11.1 cold 累计与站点熔断锁存
        if (db.ver !== 5) {
            db.th = { prerender: 0.35, prefetch: 0.12 }; db.hist = { hit: 0, miss: 0 };
            if (db.W && db.W.words > CFG.WORDS_CAP) db.W.words = CFG.WORDS_CAP;
            db.ver = 5;
        }
        this.db = db; this.now = now; this.hl = hl;
    }
    Brain.prototype.pageView = function () { this.db.pages = add(this.db.pages, this.now(), this.hl); };
    Brain.prototype.seen = function (href, day) {
        var U = this.db.U, r = U[href];
        if (!r) r = U[href] = { d: [], t: 0 };
        if (r.d.indexOf(day) < 0) { r.d.push(day); if (r.d.length > CFG.FLOW_DAYS) r.d = r.d.slice(-CFG.FLOW_DAYS); }
        r.t = this.now();
        var ks = Object.keys(U);
        if (ks.length > CFG.URL_MAX) ks.sort(function (a, b) { return U[a].t - U[b].t; }).slice(0, ks.length - CFG.URL_MAX).forEach(function (k) { delete U[k]; });
        return r.d.length >= CFG.FLOW_DAYS;
    };
    Brain.prototype.isFlow = function (href) { var r = this.db.U[href]; return !!(r && r.d.length >= CFG.FLOW_DAYS); };
    Brain.prototype.hasFlow = function () {
        var U = this.db.U;
        for (var k in U) { var d = U[k] && U[k].d; if (d && d.length >= CFG.FLOW_DAYS) return true; }
        return false;
    };

    Brain.prototype.bright = function (e) {
        var t = this.now(), pages = Math.min(10, Math.max(1, dec(this.db.pages, t, this.hl)));   // v0.11 分母封顶 10：整站页数稀释曾使 bright 上限 ~0.07、flow 永不触发
        var U = Math.min(1, dec(e.clicks, t, this.hl) / pages);
        var P = (e.confirm + 1) / (e.confirm + e.correct + 2);
        return U * P + (e.n < CFG.EXPLORE_N ? 0.2 * U : 0);
    };
    Brain.prototype.tier = function (e, b) {
        if (e.ban) return '拉黑';
        if (b >= 0.8 && e.confirm >= 10) return '核心';
        if (b >= 0.6 && e.confirm >= 3) return '常用';
        return '候选';
    };

    Brain.prototype.judge = function (v, href) {
        var best = null, W = this.db.W, E = this.db.E;
        for (var k in E) {
            var e = E[k];
            if (e.ban) continue;
            var ds = dimSim(v, e.v), sim = weighted(ds, W);
            if (sim < CFG.LIGHT_MIN) continue;
            var anchorHit = !!(e.urls && (e.urls[anchorKey(href)] || e.urls[href]));
            var b = this.bright(e);
            var score = sim * b * (anchorHit ? CFG.ANCHOR_BOOST : 1);
            if (score > 1) score = 1;
            if (!best || score > best.score) best = { key: k, sim: sim, ds: ds, b: b, score: score, tier: this.tier(e, b) };
        }
        return best;
    };

    Brain.prototype.click = function (v, href) {
        var t = this.now(), k = vecKey(v), e = this.db.E[k];
        if (!e) e = this.db.E[k] = { v: v, clicks: null, confirm: 0, correct: 0, n: 0, urls: {}, first: t };
        v.words.forEach(function (w) { if (e.v.words.indexOf(w) < 0) e.v.words.push(w); });
        if (e.v.words.length > 16) e.v.words = e.v.words.slice(-16);
        e.clicks = add(e.clicks, t, this.hl);
        e.n++; e.last = t;
        var ak = anchorKey(href);
        e.urls[ak] = (e.urls[ak] || 0) + 1;
        var us = Object.keys(e.urls);
        if (us.length > 20) us.sort(function (a, b) { return e.urls[a] - e.urls[b]; }).slice(0, us.length - 20).forEach(function (u) { delete e.urls[u]; });
        this.prune();
    };

    Brain.prototype.logScroll = function (href, hit) {
        var S = this.db.S; S.click++; if (hit) S.hit++;
        if (!hit) return;
        var L = this.db.log = this.db.log || [];
        L.push({ id: uid(), t: this.now(), href: href, mode: 'scroll', hit: true, pre: S.pre });
    };

    Brain.prototype.logScrollSum = function (href, prePage, hitPage) {
        var S = this.db.S;
        var L = this.db.log = this.db.log || [];
        L.push({ id: uid(), t: this.now(), href: href, mode: 'scrollsum', hit: hitPage > 0, pre: S.pre, prePage: prePage, hitPage: hitPage, missPage: Math.max(0, prePage - hitPage) });
    };

    Brain.prototype.learn = function (pred, hit) {
        var e = this.db.E[pred.key];
        if (!e) return;
        var W = this.db.W, H = this.db.hist;
        if (hit) { e.confirm++; H.hit++; } else { e.correct++; H.miss++; }
        var avg = DIMS.reduce(function (s, d) { return s + pred.ds[d]; }, 0) / DIMS.length;
        DIMS.forEach(function (d) {
            var g = (pred.ds[d] - avg) * (hit ? 1 : -1);
            W[d] = Math.min(0.7, Math.max(0.03, W[d] * Math.exp(CFG.LR * 4 * g)));
        });
        var z = DIMS.reduce(function (s, d) { return s + W[d]; }, 0);
        DIMS.forEach(function (d) { W[d] = +(W[d] / z).toFixed(4); });
        if (W.words > CFG.WORDS_CAP) {
            var extra = W.words - CFG.WORDS_CAP, rest = 1 - W.words;
            W.words = CFG.WORDS_CAP;
            if (rest > 1e-6) DIMS.forEach(function (d) { if (d !== 'words') W[d] = W[d] + extra * W[d] / rest; });
            DIMS.forEach(function (d) { W[d] = Math.min(0.7, Math.max(0.03, W[d])); });
            var z2 = DIMS.reduce(function (s, d) { return s + W[d]; }, 0);
            if (z2 > 0) DIMS.forEach(function (d) { W[d] = +(W[d] / z2).toFixed(4); });
            if (W.words > CFG.WORDS_CAP) W.words = CFG.WORDS_CAP;
        }
        if (!hit) {
            for (var k in this.db.E) {
                var s = this.db.E[k];
                if (k !== pred.key && s.v.from === e.v.from && s.v.region === e.v.region) s.correct += 0.25;
            }
        }
        var tot = H.hit + H.miss;
        if (tot >= 10) {
            var rate = H.hit / tot, th = this.db.th;
            if (rate > 0.6) { th.prerender = Math.max(0.2, th.prerender - 0.02); th.prefetch = Math.max(0.06, th.prefetch - 0.01); }
            if (rate < 0.3) { th.prerender = Math.min(0.7, th.prerender + 0.03); th.prefetch = Math.min(0.4, th.prefetch + 0.02); }
            H.hit *= 0.9; H.miss *= 0.9;
        }
    };

    Brain.prototype.prune = function () {
        var self = this, E = this.db.E, t = this.now();
        Object.keys(E).forEach(function (k) {
            var e = E[k];
            if (e.correct >= 8 && e.confirm === 0) e.ban = true;
            if (t - (e.last || e.first) > 60 * 864e5) delete E[k];
        });
        var keys = Object.keys(E);
        if (keys.length > CFG.MAX_ENTRIES) {
            var scored = keys.map(function (k) { return [k, self.bright(E[k])]; });
            scored.sort(function (a, b) { return a[1] - b[1]; });
            scored.slice(0, keys.length - CFG.MAX_ENTRIES).forEach(function (p) { delete E[p[0]]; });
        }
    };

    // v0.11.1 cold 熔断被挡汇总行：prePage=被挡数，hitPage=其中被用户点开数（误挡），missPage=真省下数
    Brain.prototype.logColdFuse = function (href, blocked, wouldHit) {
        var L = this.db.log = this.db.log || [];
        L.push({ id: uid(), t: this.now(), href: href, mode: 'coldfuse', hit: wouldHit > 0, scope: 'choice', prePage: blocked, hitPage: wouldHit, missPage: Math.max(0, blocked - wouldHit) });
    };

    Brain.prototype.logOutcome = function (pred, hit, href) {
        var L = this.db.log = this.db.log || [];
        L.push({ id: uid(), t: this.now(), href: href, key: pred.key, ds: pred.ds, sim: +pred.sim.toFixed(3), b: +pred.b.toFixed(3), score: +pred.score.toFixed(3), tier: pred.tier, hit: hit, mode: pred.mode || 'flow', rel: pred.rel || null, why: pred.why || null, scope: pred.scope || null, W: copy(this.db.W), th: copy(this.db.th) });
    };

    function mergeEntry(a, b) {
        if (!a) return b;
        if (!b) return a;
        var va = a.v || {}, vb = b.v || {};
        var ws = (va.words || []).slice();
        (vb.words || []).forEach(function (w) { if (ws.indexOf(w) < 0) ws.push(w); });
        var urls = {};
        [a.urls, b.urls].forEach(function (m) {
            if (!m) return;
            Object.keys(m).forEach(function (h) {
                if (!safeKey(h)) return;
                urls[h] = Math.max(urls[h] || 0, num(m[h]));
            });
        });
        var ca = a.clicks, cb = b.clicks;
        var clicks = num(ca && ca.s) >= num(cb && cb.s)
            ? (ca ? { s: num(ca.s), t: num(ca.t) } : null)
            : (cb ? { s: num(cb.s), t: num(cb.t) } : null);
        var fa = num(a.first), fb = num(b.first);
        var la = num(a.last), lb = num(b.last);
        return {
            v: { from: va.from || vb.from || '', region: va.region || vb.region || '', pat: va.pat || vb.pat || '', rank: va.rank || vb.rank || '', words: ws.slice(0, 16) },
            clicks: clicks,
            confirm: Math.max(num(a.confirm), num(b.confirm)),
            correct: Math.min(num(a.correct), num(b.correct)),
            n: Math.max(num(a.n), num(b.n)),
            urls: urls,
            first: fa && fb ? Math.min(fa, fb) : (fa || fb || 0),
            last: Math.max(la, lb),
            ban: !!(a.ban || b.ban),
        };
    }
    function maxRec(a, b) {
        var sa = num(a && a.s), sb = num(b && b.s);
        if (!a && !b) return null;
        if (!a) return { s: sb, t: num(b.t) };
        if (!b) return { s: sa, t: num(a.t) };
        return sa >= sb ? { s: sa, t: num(a.t) } : { s: sb, t: num(b.t) };
    }
    function fullW(w) {
        var d = { from: 0.15, region: 0.15, pat: 0.4, words: 0.2, rank: 0.1 }, r = {}, k;
        for (k in d) r[k] = num(w && w[k]) || d[k];
        return r;
    }
    function fullTh(th) {
        return { prerender: num(th && th.prerender) || 0.35, prefetch: num(th && th.prefetch) || 0.12 };
    }
    function mergeDb(a, b) {
        var A = (a && typeof a === 'object') ? a : {};
        var B = (b && typeof b === 'object') ? b : {};
        var ha = A.hist || {}, hb = B.hist || {};
        var wa = num(ha.hit) + num(ha.miss), wb = num(hb.hit) + num(hb.miss);
        var main = wb > wa ? B : A;
        var sa = A.S || {}, sb = B.S || {};
        var Smain = num(sb.click) > num(sa.click) ? sb : sa;
        var out = {
            W: fullW(main.W),
            th: fullTh(main.th),
            pages: maxRec(A.pages, B.pages),
            hist: { hit: Math.max(num(ha.hit), num(hb.hit)), miss: Math.max(num(ha.miss), num(hb.miss)) },
            E: {},
            U: {},
            S: { pre: num(Smain.pre), hit: num(Smain.hit), click: num(Smain.click) },
            C: (function () { var ca = A.C || {}, cb = B.C || {}, cm = num(cb.fuseUntil) > num(ca.fuseUntil) ? cb : ca;
                return { n: num(cm.n), hit: num(cm.hit), fuseUntil: num(cm.fuseUntil), blk: Math.max(num(ca.blk), num(cb.blk)) }; })(),
            ver: 5,
        };
        [A.U || {}, B.U || {}].forEach(function (m) {
            Object.keys(m).forEach(function (h) {
                if (!safeKey(h) || !m[h] || !Array.isArray(m[h].d)) return;
                var o = out.U[h] || (out.U[h] = { d: [], t: 0 });
                m[h].d.forEach(function (d) { if (o.d.indexOf(d) < 0) o.d.push(d); });
                o.d = o.d.sort().slice(-CFG.FLOW_DAYS); o.t = Math.max(o.t, num(m[h].t));
            });
        });
        var keys = Object.keys(A.E || {}).concat(Object.keys(B.E || {}));
        var seen = {};
        keys.forEach(function (k) {
            if (!safeKey(k) || seen[k]) return;
            seen[k] = 1;
            var m = mergeEntry((A.E || {})[k], (B.E || {})[k]);
            if (m) out.E[k] = m;
        });
        return out;
    }

    function transProb(table, from, to) {
        var row = table && table[from];
        if (!row || !row.n) return 0.5;                 // 冷启动中性
        var c = (row.c || {})[to], K = Math.max(1, Object.keys(row.c || {}).length);
        return (num(c) + 0.5) / (num(row.n) + 0.5 * K);  // 加性平滑
    }
    function transMul(table, from, to) { return 0.5 + Math.min(transProb(table, from, to), 0.75); }
    function mergeTrans(a, b) {
        var out = {};
        [a, b].forEach(function (t) {
            Object.keys(t || {}).forEach(function (from) {
                if (!safeKey(from)) return;
                var row = t[from]; if (!row || typeof row !== 'object') return;
                var o = out[from] || (out[from] = { n: 0, c: {} });
                o.n += num(row.n);
                o.t = Math.max(num(o.t), num(row.t));
                Object.keys(row.c || {}).forEach(function (to) {
                    if (!safeKey(to)) return;
                    o.c[to] = num(o.c[to]) + num(row.c[to]);
                });
            });
        });
        return out;
    }
    function mergePrice(a, b) {
        var out = {};
        [a, b].forEach(function (pr) {
            Object.keys(pr || {}).forEach(function (p) {
                if (!safeKey(p)) return;
                var e = pr[p]; if (!e || typeof e !== 'object') return;
                var o = out[p] || (out[p] = { b: 0, l: 0, n: 0 });
                var n = num(o.n) + num(e.n);
                if (n) {
                    o.b = Math.round((num(o.b) * num(o.n) + num(e.b) * num(e.n)) / n);
                    o.l = Math.round((num(o.l) * num(o.n) + num(e.l) * num(e.n)) / n);
                }
                o.n = n;
            });
        });
        return out;
    }

    // 短端点判定：把一段名字拆成词元，短的才用宽界，长文章 slug 只走严格界
    function shortEndpointBan(seg, maxPlain, maxCode) {
        if (!seg || seg.length > 64) return false;
        var ext = /\.[a-z0-9]{1,5}$/i.test(seg);
        var stem = seg.replace(/\.[a-z0-9]{1,5}$/i, '');
        if (!stem) return false;
        // 标题式（Star_Wars）：按文章放行；但含动作词（Logout-Now/Delete-Account）不放行，继续走短端点
        if (/^[A-Z][^_\-\s]*(?:[_\-\s]+[A-Z0-9][^_\-\s]*)+$/.test(stem) &&
            !/(?:logout|log-out|signout|delete|remove|pay|buy|order|cart|checkout|subscribe|follow|vote|like)/i.test(stem)) return false;
        var camel = /[a-z][A-Z]/.test(stem);
        var code = ext || camel || /[_\-]/.test(stem);
        var norm = stem.replace(/([a-z])([A-Z])/g, '$1-$2').toLowerCase().replace(/[_.\s+]+/g, '-');
        var n = norm.split('-').filter(Boolean).length;
        if (n <= maxPlain || (code && n <= maxCode)) return CFG.BAN_WIDE.test(norm);
        return false;
    }
    function banUrl(u) {
        if (!u) return true;
        if (/\.(?:zip|rar|7z|tar\.gz|tgz|exe|dmg|apk|pdf|mp4|m3u8)$/i.test(u.pathname)) return true;
        if (/^\/(?:api|auth|oauth)(?:\/|$)/i.test(u.pathname)) return true;
        if (/^\/(?:login|signup|sign-up|register|forgot-password|edit)(?:\/|$)/i.test(u.pathname)) return true;
        if (/\/edit\//i.test(u.pathname)) return true;   // v0.11 子路径编辑页（/owner/repo/edit/main/...）
        try { if (u.searchParams && u.searchParams.get('topic_ad') === '1') return true; } catch (e) { /* ignore */ }   // 微博广告位
        if (/^\/(?:mail|webmail)\//i.test(u.pathname)) return true;   // 网页邮箱：预取可能把信标为已读
        if (CFG.BAN_URL.test(u.pathname + u.search)) return true;
        var segs = u.pathname.split('/').filter(Boolean), last = segs.length ? segs[segs.length - 1] : '';
        try { last = decodeURIComponent(last); } catch (e) { /* keep raw */ }
        if (shortEndpointBan(last, 2, 3)) return true;
        var hit = false;
        u.searchParams.forEach(function (v) { if (!hit && v && shortEndpointBan(v, 1, 2)) hit = true; });
        return hit;
    }


    // v0.11 scroll 站点熔断：累计精度太低的站降额/停发（S.pre 累计发起，S.hit 累计命中）
    function scrollCap(S) {
        var pre = (S && S.pre) || 0, hit = (S && S.hit) || 0;
        if (pre >= 300 && hit / pre < 0.01) return 0;
        if (pre >= 100 && hit / pre < 0.02) return 2;
        return CFG.SCROLL_MAX;
    }
    // v0.11 struct 深度门：短页直接发；长页要滚过半页（视口底边过中线）才发下一页
    function structDepthOK(scrollY, vh, docH) {
        if (!vh || !docH) return true;
        if (docH <= vh * 1.5) return true;
        return (scrollY + vh) / docH >= 0.5;
    }
    // v0.11 active-sibling 只认序列：剧集/章节容器、纯数字差 1、路径仅数字段差 1。
    // 热搜/排行榜的“下一名”三条都不沾，被挡（0.10.2 日志 struct 0/37 的主因）。
    function structSiblingOK(actText, sibText, actHref, sibHref, inSeqBox) {
        if (inSeqBox) return true;
        var a = (actText || '').replace(/\s+/g, ''), b = (sibText || '').replace(/\s+/g, '');
        if (/^\d+$/.test(a) && /^\d+$/.test(b) && Math.abs(+a - +b) === 1) return true;
        try {
            var pa = new URL(actHref).pathname.split('/'), pb = new URL(sibHref).pathname.split('/');
            if (pa.length !== pb.length) return false;
            var diff = 0;
            for (var i = 0; i < pa.length; i++) {
                if (pa[i] === pb[i]) continue;
                diff++;
                var ma = pa[i].match(/^(.*?)(\d+)(\D*)$/), mb = pb[i].match(/^(.*?)(\d+)(\D*)$/);
                if (!ma || !mb || ma[1] !== mb[1] || ma[3] !== mb[3]) return false;
                if (Math.abs(+ma[2] - +mb[2]) !== 1) return false;
            }
            return diff === 1;
        } catch (e) { return false; }
    }
    // v0.11 cold 配额：站内已有 flow 时 cold 只补 2 条，不再一刀切关停
    function coldQuotaFor(hasFlow) { return hasFlow ? 2 : CFG.PREFETCH_MAX; }
    // v0.11.1 cold 站点熔断：累计候选≥30 且精度<8% 触发；锁存到 fuseUntil，精度回升不自动解除
    // （回放证明不锁存会振荡：挡下 miss 后精度回升→解除→再放低分）。触发时计数清零开新纪元，
    // 冷却期内只放行高分候选、其结果计入新纪元；冷却结束若新纪元仍≥30 且<8% 才再触发。
    var COLD_FUSE_MS = 7 * 864e5;
    function coldFuseCheck(C, now) {
        if (!C) return false;
        if (num(C.fuseUntil) > now) return true;
        return num(C.n) >= 30 && num(C.hit) / num(C.n) < 0.08;
    }
    // v0.11.1 同路径模板：数字段归一化（/voddetail/123.html → /voddetail/#.html）
    function pathTpl(pathname) { return String(pathname || '').replace(/\d+/g, '#'); }
    // v0.11.1 struct 随机参数清洗：只剥 seed 与 _（时间戳），ad/t 等可能有语义的不动
    function cleanStructHref(href) {
        try {
            var u = new URL(href, (typeof location !== 'undefined') ? location.href : undefined);
            u.searchParams.delete('seed'); u.searchParams.delete('_');
            return u.href;
        } catch (e) { return href; }
    }

    var CORE = {
        Brain: Brain, pattern: pattern, words: words, rankBand: rankBand, vecKey: vecKey,
        dimSim: dimSim, weighted: weighted, copy: copy, mergeDb: mergeDb, mergeEntry: mergeEntry,
        anchorKey: anchorKey, transProb: transProb, mergeTrans: mergeTrans, mergePrice: mergePrice,
        shortEndpointBan: shortEndpointBan, banUrl: banUrl, transMul: transMul, CFG: CFG,
        scrollCap: scrollCap, structDepthOK: structDepthOK, structSiblingOK: structSiblingOK, coldQuotaFor: coldQuotaFor,
        coldFuseCheck: coldFuseCheck, pathTpl: pathTpl, cleanStructHref: cleanStructHref
    };
    if (typeof module !== 'undefined' && module.exports && typeof document === 'undefined') { module.exports = CORE; return; }

    /* ---------------- GM 存储（油猴） ---------------- */
    function gmGet(k, dflt) {
        try {
            if (typeof GM_getValue === 'function') {
                var v = GM_getValue(k, null);
                if (v !== null && v !== undefined) {
                    if (typeof v === 'string') { try { return JSON.parse(v); } catch (e) { return dflt; } }
                    return v;
                }
                return dflt;
            }
        } catch (e) { /* ignore */ }
        try { var s = localStorage.getItem(k); return s === null ? dflt : JSON.parse(s); } catch (e2) { return dflt; }
    }
    function gmSet(k, v) {
        try {
            if (typeof GM_setValue === 'function') { GM_setValue(k, v); return; }
        } catch (e) { /* ignore */ }
        try { localStorage.setItem(k, JSON.stringify(v)); } catch (e2) { /* ignore */ }
    }
    var FLAGSKEY = '__pp5_v2_flags';
    function loadFlags() {
        try {
            var f = gmGet(FLAGSKEY, null);
            if (f && typeof f === 'object') {
                if (typeof f.heat === 'boolean') CFG.ENABLE_HEAT = f.heat;
                if (typeof f.cand === 'boolean') CFG.ENABLE_CAND = f.cand;
                if (typeof f.ctx === 'boolean') CFG.ENABLE_CTX = f.ctx;
                if (typeof f.struct === 'boolean') CFG.ENABLE_STRUCT = f.struct;
            }
        } catch (e) { /* ignore */ }
    }
    function saveFlags() { try { gmSet(FLAGSKEY, { heat: CFG.ENABLE_HEAT, cand: CFG.ENABLE_CAND, ctx: CFG.ENABLE_CTX, struct: CFG.ENABLE_STRUCT }); } catch (e) { /* ignore */ } }
    loadFlags();
    function siteKey(host) { return CFG.KEY + '::' + host; }
    function pkey(host) { return CFG.KEY + '_p::' + host; }

    var siteKnown = {};
    function registerSite(host) {
        if (!host || !safeKey(host) || siteKnown[host]) return;
        // 写入前读取最新 SITESKEY，降低跨标签页并发覆盖风险
        var a = gmGet(CFG.SITESKEY, []);
        if (!Array.isArray(a)) a = [];
        for (var i = 0; i < a.length; i++) siteKnown[a[i]] = 1;
        if (!siteKnown[host]) {
            a.push(host);
            siteKnown[host] = 1;
            gmSet(CFG.SITESKEY, a);
        }
    }

    var HL = CFG.HALF_LIFE_DAYS * 864e5;
    function load(host) { var db = gmGet(siteKey(host), {}); return (db && typeof db === 'object') ? db : {}; }
    // 读改写 + 版本号重试：降低多标签并发覆盖（GM 无事务，尽力而为）
    function mutate(key, fn, tries) {
        var vkey = key + '::v', i, out = null;
        tries = tries || 5;
        for (i = 0; i < tries; i++) {
            var ver = num(gmGet(vkey, 0)), cur = gmGet(key, null);
            out = fn(cur);
            if (num(gmGet(vkey, 0)) !== ver) continue;
            gmSet(key, out); gmSet(vkey, ver + 1);
            return out;
        }
        return null;   // 5 次冲突后不保底写，避免覆盖其他分页统计（只丢本次更新）
    }
    function appendLog(rows) {
        if (!rows || !rows.length) return;
        mutate(CFG.LOGKEY, function (all) {
            if (!Array.isArray(all)) all = [];
            var seen = {}, i;
            for (i = 0; i < all.length; i++) if (all[i] && all[i].id) seen[all[i].id] = 1;
            for (i = 0; i < rows.length; i++) if (!rows[i].id || !seen[rows[i].id]) { all.push(rows[i]); seen[rows[i].id] = 1; }
            if (all.length > CFG.LOG_MAX) all = all.slice(all.length - CFG.LOG_MAX);
            return all;
        });
    }
    function getLog() { var a = gmGet(CFG.LOGKEY, []); return Array.isArray(a) ? a : []; }
    var brainCommitted = false;
    function withBrain(fn) {
        var host = location.host, key = siteKey(host), vkey = key + '::v', i, r = null;
        brainCommitted = false;
        for (i = 0; i < 5; i++) {
            var ver = num(gmGet(vkey, 0)), db = load(host);
            if (db && db.ver !== 5 && ((db.E && Object.keys(db.E).length) || db.pages)) {
                try { gmSet(siteKey(host) + '::legacy', copy(db)); } catch (e) { /* ignore */ }
            }
            var b = new Brain(db, Date.now, HL);
            r = fn(b);
            var rows = db.log || [];
            delete db.log;
            if (num(gmGet(vkey, 0)) !== ver) continue;   // 别人改过，重新读再算
            gmSet(key, db); gmSet(vkey, ver + 1);
            registerSite(host);
            if (rows.length) appendLog(rows);
            brainCommitted = true;
            return r;
        }
        return r;   // 5 次冲突后不保底写，避免覆盖其他分页更新
    }
    function view() { withBrain(function (b) { b.pageView(); }); }

    function FROM() { return pattern(new URL(location.href)); }

    /* ---- 转移表 / 字节价格（决策层，按站分键） ---- */
    function loadTrans(host) { var t = gmGet(CFG.TRANSKEY + '::' + (host || location.host), {}); return (t && typeof t === 'object') ? t : {}; }
    function recordTrans(from, to) {
        try {
            if (!safeKey(from) || !safeKey(to)) return;
            mutate(CFG.TRANSKEY + '::' + location.host, function (t) {
                t = (t && typeof t === 'object') ? t : {};
                var row = t[from] || (t[from] = { n: 0, c: {}, t: Date.now() });
                var now = Date.now(), age = now - num(row.t || now);
                var d = Math.exp(-LN2 * age / (CFG.TRANS_HALF_LIFE_DAYS * 864e5));
                row.n = num(row.n) * d + 1;
                Object.keys(row.c || {}).forEach(function (k) { row.c[k] = num(row.c[k]) * d; });
                row.c[to] = num(row.c[to]) + 1;
                row.t = now;
                var ks = Object.keys(t);
                if (ks.length > CFG.TRANS_MAX_FROM) ks.sort(function (a, b) { return (t[a].n || 0) - (t[b].n || 0); }).slice(0, ks.length - CFG.TRANS_MAX_FROM).forEach(function (k) { delete t[k]; });
                var tk = Object.keys(row.c);
                if (tk.length > CFG.TRANS_MAX_TO) tk.sort(function (a, b) { return row.c[a] - row.c[b]; }).slice(0, tk.length - CFG.TRANS_MAX_TO).forEach(function (k) { delete row.c[k]; });
                return t;
            });
        } catch (e) { /* ignore */ }
    }
    function loadPrice(host) { var p = gmGet(CFG.PRICEKEY + '::' + (host || location.host), {}); return (p && typeof p === 'object') ? p : {}; }
    function savePriceSample(p, bytes, dur) {
        if (!bytes || !safeKey(p)) return;
        mutate(CFG.PRICEKEY + '::' + location.host, function (pr) {
            pr = (pr && typeof pr === 'object') ? pr : {};
            var e = pr[p] || (pr[p] = { b: 0, l: 0, n: 0 });
            var n = num(e.n);
            e.b = Math.round((num(e.b) * n + bytes) / (n + 1));
            e.l = Math.round((num(e.l) * n + (dur || 0)) / (n + 1));
            e.n = n + 1;
            var ks = Object.keys(pr);
            if (ks.length > 200) ks.sort(function (a, b) { return (pr[a].n || 0) - (pr[b].n || 0); }).slice(0, ks.length - 200).forEach(function (k) { delete pr[k]; });
            return pr;
        });
    }
    // 首屏加载完毕后再采集实测字节/耗时，避免 loadEventEnd 为 0
    function recordPrice() {
        try {
            if (document.readyState !== 'complete') {
                window.addEventListener('load', function () { setTimeout(recordPrice, 0); }, { once: true });
                return;
            }
            var nav = performance.getEntriesByType('navigation')[0];
            if (!nav) return;
            var bytes = num(nav.transferSize);
            try {
                var rs = performance.getEntriesByType('resource') || [], i;
                for (i = 0; i < rs.length; i++) bytes += num(rs[i].transferSize) || num(rs[i].encodedBodySize);
            } catch (e) { /* ignore */ }
            savePriceSample(pattern(new URL(location.href)), bytes, nav.loadEventEnd || nav.duration || 0);
        } catch (e) { /* ignore */ }
    }
    // SPA 换页后的增量资源字节估价
    var spaResIdx = 0, spaAt = 0, spaTimer = 0;
    try { spaResIdx = (performance.getEntriesByType('resource') || []).length; } catch (e) { /* ignore */ }
    function scheduleSpaPrice() {
        clearTimeout(spaTimer);
        var expectPath = location.pathname + location.search;
        var startIdx = spaResIdx, startAt = Date.now();
        try { spaResIdx = (performance.getEntriesByType('resource') || []).length; } catch (e) { /* ignore */ }
        spaAt = startAt;
        spaTimer = setTimeout(function () {
            if ((location.pathname + location.search) !== expectPath) return;
            try {
                var rs = performance.getEntriesByType('resource') || [];
                if (rs.length <= startIdx) return;
                var bytes = 0, i;
                for (i = startIdx; i < rs.length; i++) bytes += num(rs[i].transferSize) || num(rs[i].encodedBodySize);
                if (bytes > 0) savePriceSample(pattern(new URL(location.href)), bytes, Date.now() - startAt);
                spaResIdx = rs.length;
            } catch (e) { /* ignore */ }
        }, 1500);
    }
    function priceOf(pr, p) { var e = pr[p]; return (e && num(e.b)) ? num(e.b) : CFG.DEFAULT_BYTES; }

    function region(a) {
        var r = a.closest('nav,header,footer,aside,article,main,[role=navigation],[role=main],ul,ol,table');
        if (!r) return 'body';
        var role = r.getAttribute('role');
        return role ? role : r.tagName.toLowerCase();
    }
    function rankOf(a) {
        var box = a.closest('nav,header,footer,aside,article,main,ul,ol,table') || document.body;
        var list = box.querySelectorAll('a[href]');
        for (var i = 0; i < list.length && i < 50; i++) if (list[i] === a) return rankBand(i);
        return 'later';
    }
    function linkURL(a) {
        if (!a || !a.href || a.hasAttribute('download')) return null;
        var tgt = (a.getAttribute('target') || '').toLowerCase();
        if (tgt && tgt !== '_self') return null;
        var u;
        try { u = new URL(a.href, location.href); } catch (e) { return null; }
        if (u.origin !== location.origin) return null;
        if (u.pathname === location.pathname && u.search === location.search) return null;
        if (banUrl(u)) return null;
        var txt = (a.textContent || '').replace(/\s+/g, ' ').trim();
        if (txt && txt.length <= 24 && CFG.BAN_TEXT.test(txt)) return null;
        return u;
    }
    function vecOf(a, u) {
        return { from: FROM(), region: region(a), pat: pattern(u), words: words(a.textContent || a.getAttribute('aria-label') || ''), rank: rankOf(a) };
    }

    var stats = { prerendered: {}, prefetched: {}, tapped: {}, scrolled: {}, cold: {}, coldInfo: {}, coldTpl: {}, coldBlocked: {}, coldBlockedHit: 0, struct: {}, structHit: {}, structPending: {}, served: false };
    var preds = {};
    var settled = {};
    var clickedHref = null;
    var pageHit = false;
    var scrollHitN = 0, lastHitClick = { href: null, t: 0 }, curPageHref = location.href;
    var SID = Date.now().toString(36) + Math.random().toString(36).slice(2, 8);

    function loadP() { var a = gmGet(pkey(location.host), []); return Array.isArray(a) ? a : []; }
    function saveP(items) { gmSet(pkey(location.host), items); }

    var UA = (navigator.userAgent || '');
    var MOB = /Android|iPhone|iPad|iPod|Mobile|HarmonyOS/i.test(UA) ||
        !!(navigator.userAgentData && navigator.userAgentData.mobile);
    var MEM = navigator.deviceMemory || 0;
    var LOW_MEM = MEM > 0 && MEM <= 3;
    var conn = navigator.connection || {};
    var saveData = !!(conn.saveData || /(^|-)2g|slow-2g/.test(conn.effectiveType || ''));
    var slowNet = saveData || /(^|-)3g/.test(conn.effectiveType || '');

    function checkServed() {
        try {
            var nav = performance.getEntriesByType('navigation')[0];
            stats.served = !!(nav && (nav.activationStart > 0 || nav.deliveryType === 'navigational-prefetch'));
        } catch (e) { /* ignore */ }
    }
    function onReady() { checkServed(); view(); recoverPending(); recordPrice(); }
    if (document.prerendering) document.addEventListener('prerenderingchange', onReady, { once: true });
    else onReady();

    // 只把命中写进学习库；销账由 hitClick 在 withBrain 提交成功后统一执行（避免重试丢/重复）
    function consume(b, href) {
        if (!preds[href]) return false;
        b.learn(preds[href], true); b.logOutcome(preds[href], true, href);
        return true;
    }
    function neutral(href) { if (preds[href]) { delete preds[href]; settled[href] = 1; } }

    function onClick(e) {
        var a = e.target && e.target.closest && e.target.closest('a[href]');
        if (CFG.ENABLE_HEAT) queueHeat(e, a);   // 仅采样坐标，重计算与写库异步执行
        if (CFG.ENABLE_CTX) ctxOnClick(e);
        var u = linkURL(a);
        if (!u) return;
        // 右键不记候选集
        if (CFG.ENABLE_CAND && !(e.type === 'auxclick' && e.button === 2)) recordCand(a, u);
        var ctrl = e.ctrlKey || e.metaKey || e.shiftKey || e.altKey;
        if ((e.type === 'auxclick' && e.button === 1) || (e.type === 'click' && ctrl)) {
            hitClick(a, u);
            return;
        }
        if (e.type === 'auxclick') { neutral(u.href); return; }
        clickedHref = u.href;
        hitClick(a, u);
    }
    function hitClick(a, u) {
        if (lastHitClick.href === u.href && Date.now() - lastHitClick.t < 1500) return;
        recordTrans(FROM(), pattern(u));
        var skey = cleanStructHref(u.href);   // v0.11.1 点击带 seed/_ 原链接也对上清洗后的 struct 候选
        if (stats.struct[skey]) stats.structHit[skey] = 1;
        if (stats.coldBlocked[u.href]) { stats.coldBlockedHit++; delete stats.coldBlocked[u.href]; }   // 熔断误挡：被挡候选被点开
        var v = vecOf(a, u), day = localDay();
        var hitPred = false, scrollHit = false, cold = !!stats.cold[u.href];
        withBrain(function (b) {
            hitPred = false; scrollHit = false;   // 每次重试前归零，保证幂等
            var flow = b.seen(u.href, day);   // seen 只记天数判 flow 加成；建条目不再等跨天（v0.11 flow 激活）
            b.click(v, u.href);   // 每次点击都建/更新条目；withBrain 重试在新读的 db 上重跑，只有提交那次落盘，不重复计数
            if (consume(b, u.href)) hitPred = true;
            if (!flow && !cold) { scrollHit = !!(scrollPre && scrollPre[u.href]); b.logScroll(u.href, scrollHit); }
            if (cold && !hitPred && stats.coldInfo[u.href]) {
                b.db.C.n++; b.db.C.hit++;   // v0.11.1 cold 熔断累计（与日志分母同口径：做出选择的候选）
                var ci = stats.coldInfo[u.href];
                if (ci.j) { b.learn(ci.j, true); b.logOutcome(Object.assign({}, ci.j, { mode: 'cold' }), true, u.href); }   // v0.11 ci.j 无 mode，曾默认记 flow 漏账
                else b.logOutcome({ key: 'cold', ds: null, sim: ci.score, b: 0, score: ci.score, tier: '冷启动', mode: 'cold' }, true, u.href);
            }
            if (stats.struct[skey]) {
                var st = stats.struct[skey];
                b.logOutcome({
                    key: 'struct', ds: null, sim: +st.conf, b: 0, score: +st.conf,
                    tier: '结构', mode: 'struct', rel: st.rel, why: st.why, scope: 'choice'
                }, true, u.href);
            }
        });
        if (brainCommitted) {
            lastHitClick = { href: u.href, t: Date.now() };
            if (scrollPre && scrollPre[u.href]) { scrollHitN++; delete scrollPre[u.href]; }
        }
        if (brainCommitted && cold) delete stats.coldInfo[u.href];
        if (brainCommitted && stats.struct[skey]) delete stats.struct[skey];   // 结构命中已落日志，销账防重复
        if (!brainCommitted) return;   // 写库失败：不销账，保证下次还能再学
        if (hitPred) { delete preds[u.href]; settled[u.href] = 1; pageHit = true; }
        if (!cold && CFG.ENABLE_CTX) ctxStat({ click: 1, hit: scrollHit ? 1 : 0 });
    }

    /* ---------------- v0.7 情景层：独立小容器，判握姿与环境，输出概率 ---------------- */
    var sens = { beta: [], gamma: [], acc: [], ori: false, mot: false, lastO: 0, lastM: 0, on: false };
    var tapX = [], tapY = [], swipeX = [], swipeCur = null, pageStart = Date.now();
    function pushCap(a, v, n) { a.push(v); if (a.length > n) a.shift(); }
    function recentVals(a, ms) { var t = Date.now() - ms, out = [], i; for (i = 0; i < a.length; i++) if (a[i].t >= t) out.push(a[i].v); return out; }
    function mean(a) { var s = 0, i; for (i = 0; i < a.length; i++) s += a[i]; return a.length ? s / a.length : 0; }
    function sd(a) { var m = mean(a), s = 0, i; for (i = 0; i < a.length; i++) s += (a[i] - m) * (a[i] - m); return a.length ? Math.sqrt(s / a.length) : 0; }
    function onOri(e) {
        if (e.beta === null || e.beta === undefined) return;
        var t = Date.now(); if (t - sens.lastO < 200) return; sens.lastO = t; sens.ori = true;
        pushCap(sens.beta, { t: t, v: e.beta }, 30); pushCap(sens.gamma, { t: t, v: e.gamma || 0 }, 30);
    }
    function onMot(e) {
        var g = e.accelerationIncludingGravity;
        if (!g || g.x === null || g.x === undefined) return;
        var t = Date.now(); if (t - sens.lastM < 50) return; sens.lastM = t; sens.mot = true;
        pushCap(sens.acc, { t: t, v: Math.sqrt(g.x * g.x + g.y * g.y + g.z * g.z) }, 60);
    }
    function startSensors() {
        if (!CFG.ENABLE_CTX || sens.on) return;
        sens.on = true;
        try { window.addEventListener('deviceorientation', onOri, { passive: true }); } catch (e) { /* 无传感器 */ }
        try { window.addEventListener('devicemotion', onMot, { passive: true }); } catch (e) { /* 无传感器 */ }
    }
    function stopSensors() {
        if (!sens.on) return;
        sens.on = false;
        try { window.removeEventListener('deviceorientation', onOri); } catch (e) { /* ignore */ }
        try { window.removeEventListener('devicemotion', onMot); } catch (e) { /* ignore */ }
    }
    function requestSensors() {
        var ask = function (C) {
            return new Promise(function (res) {
                try {
                    if (C && typeof C.requestPermission === 'function') C.requestPermission().then(res).catch(function () { res('denied'); });
                    else res('granted');
                } catch (e) { res('denied'); }
            });
        };
        Promise.all([ask(window.DeviceOrientationEvent), ask(window.DeviceMotionEvent)]).then(function (r) {
            startSensors();
            alert('传感器：' + r.join(' / ') + '（无权限时用点击热度兜底）');
        });
    }
    startSensors();

    try { var _sw = loadCtx(); if (Array.isArray(_sw.swipe) && _sw.swipe.length) swipeX = _sw.swipe.slice(-20); } catch (e) { /* ignore */ }

    function ctxDefault() {
        var arm = function () { return { pre: 0, hit: 0, click: 0 }; };
        return { cv: 1, since: Date.now(), W: arm(), A: arm(), B: arm(), pred: { browse: 0, task: 0 }, pose: { lie: 0, sit: 0, walk: 0 }, hand: { l: 0, r: 0, both: 0 }, hold: { l: 0, r: 0, both: 0, '?': 0 }, sensor: { ori: 0, mot: 0, none: 0 }, tired: 0, afterTired: 0, tiredAt: 0, tags: [], swipe: [], agree: { n: 0, ok: 0 } };
    }
    function loadCtx() {
        var c = gmGet(CFG.CTXKEY + '::' + location.host, null);
        if (!c || typeof c !== 'object' || c.cv !== 1) return ctxDefault();
        var d = ctxDefault();
        if (!c.hold) c.hold = d.hold;
        if (!c.pose) c.pose = d.pose;
        if (!c.hand) c.hand = d.hand;
        if (!c.sensor) c.sensor = d.sensor;
        if (typeof c.tired !== 'number') c.tired = 0;
        if (typeof c.afterTired !== 'number') c.afterTired = 0;
        if (typeof c.tiredAt !== 'number') c.tiredAt = 0;
        if (!Array.isArray(c.tags)) c.tags = [];
        if (!Array.isArray(c.swipe)) c.swipe = [];
        if (!c.agree) c.agree = d.agree;
        return c;
    }
    function saveCtx(c) { try { gmSet(CFG.CTXKEY + '::' + location.host, c); } catch (e) { /* ignore */ } }
    var ARM = (function () {
        if (!CFG.ENABLE_CTX) return 'B';
        var c = loadCtx();
        if (Date.now() - c.since < CFG.CTX_WARM_DAYS * 864e5) return 'W';
        return parseInt(SID.slice(-1), 36) % 2 ? 'A' : 'B';
    })();
    function ctxStat(d) {
        if (!CFG.ENABLE_CTX) return;
        var c = loadCtx(), g = c[ARM] || (c[ARM] = { pre: 0, hit: 0, click: 0 });
        g.pre += d.pre || 0; g.hit += d.hit || 0; g.click += d.click || 0;
        saveCtx(c);
    }
    function argmax(o) { var k, best = null; for (k in o) if (best === null || o[k] > o[best]) best = k; return best; }
    function inferHold() {
        var now = Date.now(), sv = [], i, s;
        for (i = 0; i < swipeX.length; i++) {
            s = swipeX[i];
            if (now - (s.t || 0) > CFG.HOLD_WINDOW_MS) continue;
            sv.push(typeof s === 'number' ? s : (s.span > 0.5 ? s.x0 : s.m));
        }
        var sx = sv.length >= 6 ? sv : null;
        var cx = tapX.length >= 5 ? tapX : null;
        if (!sx && !cx) return '?';
        var my = tapY.length ? mean(tapY) : 0.5;
        if (!sx && my > 0.78) return '?';
        var mx = sx ? mean(sx) : mean(cx);
        if (mx < 0.42) return 'l';
        if (mx > 0.58) return 'r';
        return 'both';
    }
    function inferCtx() {
        var vw = window.innerWidth || 1, vh = window.innerHeight || 1;
        var betas = recentVals(sens.beta, 5000), gammas = recentVals(sens.gamma, 5000), accs = recentVals(sens.acc, 2000);
        var beta = betas.length ? mean(betas.map(Math.abs)) : null, gamma = gammas.length ? mean(gammas.map(Math.abs)) : null;
        var accSd = accs.length >= 10 ? sd(accs) : null;
        var pose = { lie: 0.33, sit: 0.34, walk: 0.33 };
        if (accSd !== null && accSd > 1.2) pose = { lie: 0.05, sit: 0.15, walk: 0.8 };
        else if (beta !== null) {
            if (beta < 25 || (gamma !== null && gamma > 60 && vh > vw)) pose = { lie: 0.7, sit: 0.25, walk: 0.05 };
            else if (beta <= 75) pose = { lie: 0.2, sit: 0.75, walk: 0.05 };
            else pose = { lie: 0.35, sit: 0.55, walk: 0.1 };
        }
        var hand = { l: 0.33, r: 0.33, both: 0.34 };
        if (tapX.length >= 5) {
            var m = mean(tapX), w = Math.min(1, tapX.length / 20);
            var h0 = m > 0.58 ? { l: 0.1, r: 0.7, both: 0.2 } : (m < 0.42 ? { l: 0.7, r: 0.1, both: 0.2 } : { l: 0.2, r: 0.3, both: 0.5 });
            hand = { l: +(h0.l * w + 0.33 * (1 - w)).toFixed(2), r: +(h0.r * w + 0.33 * (1 - w)).toFixed(2), both: +(h0.both * w + 0.34 * (1 - w)).toFixed(2) };
        }
        var now = Date.now(), recent = 0, i;
        for (i = 0; i < (scrollRecent || []).length; i++) if (now - scrollRecent[i] <= 10000) recent++;
        var kind = pageKind(), net = netType(), hr = new Date().getHours(), s = 0;
        if (kind === 'video' || kind === 'game') s += 1.5;
        if (kind === 'pay' || kind === 'search' || kind === 'shop') s -= 1.2;
        if (recent >= 3) s += 0.8;
        if (now - pageStart > 60000) s += 0.5;
        if (net === 'wifi') s += 0.4; else if (net === 'cell') s -= 0.8;
        if (hr >= 22 || hr < 6) s += 0.6; else if (hr >= 18) s += 0.3;
        if (vw > vh) s += 0.8;
        s += pose.lie * 1.2 - pose.walk * 1.5;
        var ae = document.activeElement;
        if (ae && /^(INPUT|TEXTAREA|SELECT)$/.test(ae.tagName)) s -= 1.0;
        var p = 1 / (1 + Math.exp(-s));
        return { browse: +p.toFixed(2), hand: hand, pose: pose, hold: inferHold(), src: { ori: sens.ori, mot: sens.mot, taps: tapX.length } };
    }
    var ctxQ = [];
    function ctxOnClick(e) {
        try {
            if (!e || typeof e.clientX !== 'number') return;
            var vw = window.innerWidth || 1, vh = window.innerHeight || 1;
            var x0 = Math.max(0, Math.min(1, e.clientX / vw));
            var y0 = Math.max(0, Math.min(1, e.clientY / vh));
            pushCap(tapX, x0, 20); pushCap(tapY, y0, 20);
            var now = Date.now(), ry = 0, n = 0, i;
            for (i = 0; i < tapY.length - 1; i++) { ry += tapY[i]; n++; }
            ry = n ? ry / n : y0;
            var tired = (tapY.length >= 6 && y0 > ry + 0.15);
            var x = inferCtx();
            ctxQ.push({ x: x, tired: tired, now: now, ori: sens.ori, mot: sens.mot });
            setTimeout(flushCtx, 0);
        } catch (err) { /* 采集失败不影响主流程 */ }
    }
    function flushCtx() {
        if (!ctxQ.length) return;
        try {
            var c = loadCtx();
            while (ctxQ.length) {
                var q = ctxQ.shift(), x = q.x;
                c.pred[x.browse >= 0.5 ? 'browse' : 'task']++;
                c.pose[argmax(x.pose)]++;
                c.hand[argmax(x.hand)]++;
                c.hold[x.hold] = (c.hold[x.hold] || 0) + 1;
                if (q.ori) c.sensor.ori++;
                if (q.mot) c.sensor.mot++;
                if (!q.ori && !q.mot) c.sensor.none++;
                if (q.tired) { c.tired++; c.tiredAt = q.now; }
            }
            saveCtx(c);
        } catch (err) { ctxQ.length = 0; }
    }
    function ctxAfterTired() {
        if (!CFG.ENABLE_CTX) return;
        try {
            var c = loadCtx(), now = Date.now();
            if (c.tiredAt && now - c.tiredAt <= CFG.CTX_TIRED_MS) { c.afterTired++; c.tiredAt = 0; saveCtx(c); }
        } catch (e) { /* ignore */ }
    }
    function ctxTag(label) {
        var x = inferCtx(), c = loadCtx();
        c.tags.push({ t: Date.now(), label: label, browse: x.browse, pose: argmax(x.pose), hand: argmax(x.hand), hold: x.hold, src: x.src });
        if (c.tags.length > 200) c.tags = c.tags.slice(-200);
        c.agree.n++;
        if ((label === 'browse') === (x.browse >= 0.5)) c.agree.ok++;
        saveCtx(c);
        return x;
    }
    function ctxReport() {
        flushCtx();
        var c = loadCtx(), rate = function (g) { return { 预取: g.pre, 点击: g.click, 命中: g.hit, 预取命中率: g.pre ? +(g.hit / g.pre).toFixed(2) : null, 点击覆盖率: g.click ? +(g.hit / g.click).toFixed(2) : null }; };
        return {
            阶段: ARM === 'W' ? '只记（前 ' + CFG.CTX_WARM_DAYS + ' 天）' : 'A/B 对照', 本页分组: ARM, 当前判断: inferCtx(),
            传感器: c.sensor, 点击时判断: { 刷用: c.pred, 姿势: c.pose, 手: c.hand, 托底手: c.hold }, 费力: { 下拉: c.tired, 之后返回或退出: c.afterTired },
            只记期: rate(c.W), A组用情景: rate(c.A), B组不用: rate(c.B),
            手动标注: { 条数: c.agree.n, 一致率: c.agree.n ? +(c.agree.ok / c.agree.n).toFixed(2) : null },
        };
    }

    /* ---------------- 点击热区登记（只记录，异步落库不阻塞跳转） ---------------- */
    function zeros(n) { var a = [], i; for (i = 0; i < n; i++) a.push(0); return a; }
    function heatCtxDefault() {
        return {
            portrait: 0, landscape: 0, day: 0, evening: 0, night: 0,
            wifi: 0, cell: 0, unknownNet: 0, s0: 0, s1: 0, s2: 0, atBottom: 0,
            kind: { video: 0, game: 0, pay: 0, search: 0, shop: 0, article: 0 },
        };
    }
    function heatModeDefault() { return { n: 0, grid: zeros(16), side: [0, 0, 0], ex: { top: 0, bottom: 0, land: 0, noLink: 0 } }; }
    function heatDefault() {
        return { hv: 2, n: 0, grid: zeros(16), colN: {}, col: [0, 0, 0, 0], side: [0, 0, 0], ex: { top: 0, bottom: 0, land: 0, noLink: 0 }, ctx: heatCtxDefault(), mode: { task: heatModeDefault(), leisure: heatModeDefault() }, since: Date.now() };
    }
    function loadHeat() {
        var h = gmGet(CFG.HEATKEY + '::' + location.host, null);
        if (!h || typeof h !== 'object') return null;
        var d = heatDefault();
        if (!Array.isArray(h.grid) || h.grid.length !== 16) h.grid = d.grid;
        if (!h.colN || typeof h.colN !== 'object') h.colN = {};
        if (!Array.isArray(h.col)) h.col = d.col;
        if (!Array.isArray(h.side)) h.side = d.side;
        if (!h.ex || typeof h.ex !== 'object') h.ex = d.ex;
        if (typeof h.n !== 'number') h.n = 0;
        if (h.hv !== 2) { h.hv = 2; h.ctx = d.ctx; h.mode = d.mode; }
        return h;
    }
    function pageKind() {
        var s = (location.host + ' ' + location.pathname).toLowerCase();
        if (/video|bilibili|youtube|iqiyi|youku|douyin|tiktok|netflix|v\.qq/.test(s)) return 'video';
        if (/game|steam|taptap|4399/.test(s)) return 'game';
        if (/pay|checkout|cart|wallet|alipay|wechatpay/.test(s)) return 'pay';
        if (/search|baidu|bing|google|query/.test(s)) return 'search';
        if (/shop|mall|taobao|tmall|jd\.|pinduoduo|amazon/.test(s)) return 'shop';
        return 'article';
    }
    function netType() {
        var c = navigator.connection || {}, t = (c.type || '').toLowerCase();
        if (t === 'wifi' || t === 'ethernet') return 'wifi';
        if (t === 'cellular') return 'cell';
        return 'unknownNet';
    }
    function inferMode(kind, net, recent) {
        if (kind === 'video' || kind === 'game') return 'leisure';
        if (kind === 'pay' || kind === 'search' || kind === 'shop') return 'task';
        if (recent >= 3) return 'leisure';
        var hr = new Date().getHours();
        if (net === 'cell') return 'task';
        if (hr >= 22 || hr < 6) return 'leisure';
        return 'task';
    }
    function detectCols(vw, vh, ar) {
        var list = (typeof visible !== 'undefined' && visible && visible.size) ? Array.from(visible) : document.querySelectorAll('a[href]');
        var buckets = [], seen = {}, i, r;
        var minW = vw * 0.28, gap = vw * 0.2;
        for (i = 0; i < list.length && i < 80; i++) {
            if (!list[i] || !list[i].isConnected) continue;
            r = list[i].getBoundingClientRect();
            if (r.width < minW || r.width < 8 || r.height < 8 || r.bottom < 0 || r.top > vh) continue;
            var b = Math.round(r.left / 8) * 8;
            if (!seen[b]) { seen[b] = 1; buckets.push(b); }
        }
        buckets.sort(function (x, y) { return x - y; });
        var cols = [];
        buckets.forEach(function (b) {
            if (!cols.length || b - cols[cols.length - 1].right > gap) cols.push({ left: b, right: b });
            else cols[cols.length - 1].right = b;
        });
        if (!cols.length || cols.length > 4) cols = [{ left: 0, right: 0 }];
        var ci = 0;
        if (ar) {
            var best = 1e9;
            cols.forEach(function (c, idx) { var dd = Math.abs(ar.left - c.left); if (dd < best) { best = dd; ci = idx; } });
        }
        return { n: cols.length, ci: ci };
    }
    var heatQ = [];
    function queueHeat(e, a) {
        try {
            if (!e || typeof e.clientX !== 'number' || typeof e.clientY !== 'number') return;
            var vw = window.innerWidth || document.documentElement.clientWidth || 1;
            var vh = window.innerHeight || document.documentElement.clientHeight || 1;
            if (!vw || !vh) return;
            var x = Math.max(0, Math.min(1, e.clientX / vw));
            var y = Math.max(0, Math.min(1, e.clientY / vh));
            var now = Date.now(), recent = 0, i;
            for (i = 0; i < (scrollRecent || []).length; i++) if (now - scrollRecent[i] <= 10000) recent++;
            var sh = (document.body && document.body.scrollHeight) || (document.documentElement && document.documentElement.scrollHeight) || 0;
            var atBottom = sh > 0 && ((window.scrollY || 0) + vh >= sh - 8);
            heatQ.push({
                x: x, y: y, vw: vw, vh: vh, now: now,
                ar: (a && a.getBoundingClientRect) ? a.getBoundingClientRect() : null,
                hasLink: !!a, recent: recent, atBottom: atBottom,
                kind: pageKind(), net: netType(), hr: new Date().getHours(),
            });
            setTimeout(flushHeat, 0);
        } catch (err) { /* ignore */ }
    }
    function flushHeat() {
        if (!heatQ.length) return;
        try {
            var h = loadHeat() || heatDefault();
            while (heatQ.length) {
                var q = heatQ.shift();
                var cols = detectCols(q.vw, q.vh, q.ar);
                var mode = inferMode(q.kind, q.net, q.recent);
                var ori = q.vw > q.vh ? 'landscape' : 'portrait';
                var tod = (q.hr >= 22 || q.hr < 6) ? 'night' : (q.hr >= 18 ? 'evening' : 'day');
                var band = q.recent >= 3 ? 's2' : (q.recent >= 1 ? 's1' : 's0');
                var gi = Math.min(3, Math.floor(q.y * 4)) * 4 + Math.min(3, Math.floor(q.x * 4));
                var si = q.x < 0.34 ? 0 : (q.x < 0.67 ? 1 : 2);

                h.n++;
                h.grid[gi]++;
                var ck = '' + cols.n;
                h.colN[ck] = (h.colN[ck] || 0) + 1;
                if (cols.ci >= 0 && cols.ci < 4) h.col[cols.ci]++;
                h.side[si]++;
                if (q.y < 0.2) h.ex.top++;
                if (q.y > 0.85) h.ex.bottom++;
                if (q.vw > q.vh) h.ex.land++;
                if (!q.hasLink) h.ex.noLink++;

                h.ctx[ori]++; h.ctx[tod]++; h.ctx[q.net]++; h.ctx[band]++;
                if (q.atBottom) h.ctx.atBottom++;
                if (!h.ctx.kind) h.ctx.kind = {};
                h.ctx.kind[q.kind] = (h.ctx.kind[q.kind] || 0) + 1;

                var m = h.mode[mode];
                m.n++; m.grid[gi]++; m.side[si]++;
                if (q.y < 0.2) m.ex.top++;
                if (q.y > 0.85) m.ex.bottom++;
                if (q.vw > q.vh) m.ex.land++;
                if (!q.hasLink) m.ex.noLink++;
                h.last = q.now;
            }
            gmSet(CFG.HEATKEY + '::' + location.host, h);
        } catch (err) { heatQ.length = 0; }
    }

    /* v0.8.3+ 候选集登记：点击链接时记下当时可见的候选链接（归一化中心/尺寸/路径型）与被点下标 */
    var candQ = [];
    function loadCand(host) { var d = gmGet(CFG.CANDKEY + '::' + (host || location.host), null); return (d && Array.isArray(d.ev)) ? d : null; }
    var candTasks = [], geoCache = {}, geoAt = 0, geoTimer = 0;
    // 停滚/空闲时缓存可见链接几何快照（过滤外站/伪链接/危险端点/视口外缓冲区）；点击时不再现读 DOM
    function classifyLink(el) {
        if (!el || !el.href) return null;
        var u;
        try { u = new URL(el.href, location.href); } catch (e) { return { href: el.href, why: 'bad-url' }; }
        if (u.origin !== location.origin) return { href: u.href, why: 'cross-origin' };
        if (u.pathname === location.pathname && u.search === location.search) return { href: u.href, why: 'self' };
        if (el.hasAttribute('download')) return { href: u.href, why: 'download' };
        var tgt = (el.getAttribute('target') || '').toLowerCase();
        if (tgt && tgt !== '_self') return { href: u.href, why: 'target' };
        if (banUrl(u)) return { href: u.href, why: 'ban' };
        return { href: u.href, u: u, ok: true };
    }
    function refreshGeo() {
        try {
            var vw = window.innerWidth || document.documentElement.clientWidth || 0;
            var vh = window.innerHeight || document.documentElement.clientHeight || 0;
            if (!vw || !vh) return;
            var arr = (typeof visible !== 'undefined' && visible) ? Array.from(visible) : [];
            var entries = [], byHref = {};
            for (var i = 0; i < arr.length; i++) {
                var el = arr[i];
                if (!el || !el.isConnected) continue;
                var cls = classifyLink(el);
                if (!cls) continue;
                try {
                    var r = el.getBoundingClientRect();
                    if (!r || r.width <= 0 || r.height <= 0) continue;
                    if (r.bottom < 0 || r.top > vh || r.right < 0 || r.left > vw) continue;
                    var lu = cls.u || new URL(cls.href);
                    var e = { href: cls.href, l: r.left, t: r.top, w: r.width, h: r.height, r: r.right, b: r.bottom, area: r.width * r.height, pat: pattern(lu), ok: !!cls.ok, why: cls.why || '' };
                    var prevIdx = byHref[cls.href];
                    if (prevIdx === undefined) { byHref[cls.href] = entries.length; entries.push(e); }
                    else if (e.area > entries[prevIdx].area) entries[prevIdx] = e;
                } catch (err) { /* ignore */ }
            }
            if (entries.length > CFG.CAND_SCAN_MAX) {
                // 超量按空间位置等距抽样，避免插入顺序截断偏向先出现的链接
                entries.sort(function (x, y) { return (x.t - y.t) || (x.l - y.l); });
                var step = entries.length / CFG.CAND_SCAN_MAX, picked = [];
                for (var k = 0; k < CFG.CAND_SCAN_MAX; k++) picked.push(entries[Math.floor(k * step)]);
                entries = picked;
            }
            var g = {};
            entries.forEach(function (e) { g[e.href] = e; });
            geoCache = g; geoAt = Date.now();
        } catch (e) { /* ignore */ }
    }
    function scheduleGeo() {
        if (geoTimer) return;
        geoTimer = setTimeout(function () { geoTimer = 0; refreshGeo(); }, 500);
    }

    /* ---------------- v0.9 内部结构 provider（通用，不依赖具体站点） ---------------- */
    var structCache = null;
    var STRUCT_ACT_SEL = 'a.active, a.current, a.cur, a.btn-warm, [aria-current="page"], [aria-current="step"], .pagination li.active, .pager li.active, [class*="pagination"] li.active, [class*="pager"] li.active';
    var STRUCT_PAGE_SEL = '.pagination a, .pager a, [class*="pagination"] a, [class*="pager"] a';
    var STRUCT_PLAY_SEL = '.playlist, [class*="playlist"], [class*="episode"]';
    var STRUCT_BOX_SEL = 'ul, ol, table, div[class*="list"], div[class*="episode"], div[class*="playlist"], div[class*="chapter"]';
    function structUrlOK(u) {
        if (!u || u.origin !== location.origin) return false;
        if (u.pathname === location.pathname && u.search === location.search) return false;
        if (banUrl(u)) return false;
        return true;
    }
    function structAdd(map, order, href, rel, conf, why, el) {
        if (!href) return;
        if (el && el.tagName === 'A') {
            if (el.hasAttribute('download')) return;
            var tgt = (el.getAttribute('target') || '').toLowerCase();
            if (tgt && tgt !== '_self') return;
            var txt = (el.textContent || '').replace(/\s+/g, ' ').trim();
            if (txt && txt.length <= 24 && CFG.BAN_TEXT.test(txt)) return;
        }
        var u;
        try { u = new URL(cleanStructHref(href), location.href); } catch (e) { return; }   // v0.11.1 剥 seed/_ 后再登记/预取
        if (!structUrlOK(u)) return;
        var prev = map[u.href];
        if (!prev) {
            if (order.length >= CFG.STRUCT_MAX_CAND) return;
            map[u.href] = { href: u.href, rel: rel, conf: conf, why: why };
            order.push(u.href);
        } else if (conf > prev.conf || (rel === 'next' && prev.rel !== 'next')) {
            prev.rel = rel;
            prev.conf = Math.max(prev.conf, conf);
            prev.why = why;
        }
    }
    function structPageType() {
        var s = location.pathname;
        if (/\/(?:vodplay|vod\/play|play|watch)\//i.test(s)) return 'play';
        if (/\/(?:list|category|type)\//i.test(s)) return 'list';
        if (/\/(?:read|chapter|book)\//i.test(s)) return 'article';
        return 'detail';
    }
    // 避开顶部/底部站点导航栏，优先取分页、剧集列表或正文区域内的高亮项
    function pickStructActive() {
        var acts = document.querySelectorAll(STRUCT_ACT_SEL), best = null, bestScore = -1, i, el;
        var m = location.pathname.match(/(\d+)\/?$/), pageNo = (m && m[1]) || '';
        if (!pageNo) { try { pageNo = new URLSearchParams(location.search).get('page') || ''; } catch (e) { /* ignore */ } }
        for (i = 0; i < acts.length; i++) {
            el = acts[i];
            var inEpisode = el.closest('[class*="playlist"], [class*="episode"], [class*="chapter"]');
            var inPage = el.closest('.pagination, .pager, [class*="pagination"], [class*="pager"]');
            var inNav = el.closest('header, footer, nav, [role="navigation"], .navbar, .nav-menu, [class*="header"]');
            if (inNav && !inEpisode && !inPage) continue;
            var sc = (inEpisode ? 4 : 0) + (inPage ? 3 : 0) + (el.closest('main, article, [role="main"]') ? 2 : 0);
            if (pageNo && (el.textContent || '').trim() === pageNo) sc += 1;
            if (sc > bestScore) { bestScore = sc; best = el; }
        }
        return best;
    }
    function structCurrent() {
        var act = pickStructActive();
        if (!act) return null;
        return { kind: 'node', id: '', text: (act.textContent || '').replace(/\s+/g, ' ').trim().slice(0, 20) };
    }
    function buildStructure() {
        try {
            var vw = window.innerWidth || document.documentElement.clientWidth || 0;
            var vh = window.innerHeight || document.documentElement.clientHeight || 0;
            if (!vw || !vh) return null;
            var map = {}, order = [], i, el, rel, txt;
            var rels = document.querySelectorAll('a[rel], link[rel]');
            for (i = 0; i < rels.length; i++) {
                el = rels[i];
                rel = (el.getAttribute('rel') || '').toLowerCase();
                if (/\bnext\b/.test(rel)) structAdd(map, order, el.href, 'next', 0.9, 'rel-next', el);
                else if (/\bprev\b/.test(rel)) structAdd(map, order, el.href, 'prev', 0.9, 'rel-prev', el);
            }
            var pags = document.querySelectorAll(STRUCT_PAGE_SEL);
            for (i = 0; i < pags.length; i++) {
                el = pags[i];
                txt = (el.textContent || '').replace(/\s+/g, '');
                if (/下一页|下页|next|›|»/i.test(txt)) structAdd(map, order, el.href, 'next', 0.75, 'pagination', el);
                else if (/上一页|上页|prev|‹|«/i.test(txt)) structAdd(map, order, el.href, 'prev', 0.75, 'pagination', el);
            }
            var act = pickStructActive();
            if (act) {
                var actLink = (act.tagName === 'A' && act.href) ? act
                    : (act.closest('a[href]') || act.querySelector('a[href]'));
                var box = actLink && actLink.closest(STRUCT_BOX_SEL);
                // v0.11 序列容器判定：剧集/章节/播放列表内才无条件认 sibling；普通列表（热搜/排行）走数字序列校验
                var inSeqBox = !!(act.closest('[class*="playlist"], [class*="episode"], [class*="chapter"]') ||
                    (box && box.closest && box.closest('[class*="playlist"], [class*="episode"], [class*="chapter"]')));
                var sibOK = function (sib) {
                    return sib && structSiblingOK(act.textContent, sib.textContent,
                        actLink ? actLink.href : location.href, sib.href, inSeqBox);
                };
                if (actLink && box) {
                    var ls = box.querySelectorAll('a[href]'), idx = -1, k;
                    for (k = 0; k < ls.length; k++) if (ls[k] === actLink) { idx = k; break; }
                    if (idx >= 0) {
                        if (sibOK(ls[idx + 1])) structAdd(map, order, ls[idx + 1].href, 'next', 0.7, 'active-sibling', ls[idx + 1]);
                        if (sibOK(ls[idx - 1])) structAdd(map, order, ls[idx - 1].href, 'prev', 0.7, 'active-sibling', ls[idx - 1]);
                    }
                } else if (!actLink) {
                    // 兼容分页当前页为 <li class="active"><span>2</span></li> 或 <span aria-current="page">2</span>
                    var curLi = act.closest('li') || act;
                    var pickA = function (node) { return !node ? null : (node.tagName === 'A' && node.href ? node : node.querySelector('a[href]')); };
                    var nA = pickA(curLi.nextElementSibling), pA = pickA(curLi.previousElementSibling);
                    if (sibOK(nA)) structAdd(map, order, nA.href, 'next', 0.7, 'active-sibling', nA);
                    if (sibOK(pA)) structAdd(map, order, pA.href, 'prev', 0.7, 'active-sibling', pA);
                }
            }
            var arr = (typeof visible !== 'undefined' && visible) ? Array.from(visible) : [];
            for (i = 0; i < arr.length && i < CFG.STRUCT_MAX_CAND; i++) {
                el = arr[i];
                var a = linkURL(el);
                if (!a) continue;
                var rg = region(el);
                structAdd(map, order, a.href, 'nav', rg === 'body' ? 0.35 : 0.45, 'region:' + rg + ':' + rankOf(el), el);
            }
            var cands = order.map(function (h) { return map[h]; });
            cands.sort(function (x, y) {
                var rx = x.rel === 'next' ? 2 : (x.rel === 'prev' ? 0 : 1);
                var ry = y.rel === 'next' ? 2 : (y.rel === 'prev' ? 0 : 1);
                return (ry - rx) || (y.conf - x.conf);
            });
            var parsed = [], gaps = [];
            if (document.querySelector('nav, header')) parsed.push('nav');
            if (document.querySelector('main, article')) parsed.push('main');
            if (document.querySelector(STRUCT_PLAY_SEL)) parsed.push('episode-list');
            if (document.querySelector('iframe')) gaps.push('cross-origin-iframe');
            if (document.querySelector('[class*="virtual"], [class*="vlist"]')) gaps.push('virtual-list');
            var cols = 1;
            try { cols = detectCols(vw, vh, null).n; } catch (e) { /* ignore */ }
            return {
                proto: 1, msg: 'structure', src: 'inline',
                pageId: location.pathname + location.search, url: location.href,
                pattern: FROM(), pageType: structPageType(), current: structCurrent(),
                viewport: { w: vw, h: vh, cols: cols, unit: 'css-px' },
                candidates: cands, complete: { parsed: parsed, gaps: gaps }, ts: Date.now()
            };
        } catch (e) { return null; }
    }
    function getStructure() {
        if (!CFG.ENABLE_STRUCT) return null;
        var pid = location.pathname + location.search, now = Date.now();
        if (structCache && structCache.pageId === pid && now - structCache.ts < CFG.STRUCT_TTL_MS) return structCache;
        structCache = buildStructure();
        return structCache;
    }

    function recordCand(a, u) {
        try {
            var vw = window.innerWidth || document.documentElement.clientWidth || 0;
            var vh = window.innerHeight || document.documentElement.clientHeight || 0;
            if (!vw || !vh || !a || !u) return;
            var ar = null;
            try { ar = a.getBoundingClientRect(); } catch (e) { /* ignore */ }
            var geo = geoCache, hrefs = Object.keys(geo);
            if (hrefs.indexOf(u.href) < 0) hrefs.push(u.href);
            candTasks.push({ u: u, ar: ar, vw: vw, vh: vh, geo: geo, hrefs: hrefs, from: FROM(), t: Date.now(), mob: MOB ? 1 : 0 });
            setTimeout(collectCand, 0);   // 遍历/pattern 异步；rect 用快照，SPA 卸载也不丢
        } catch (err) { /* 采集失败不影响主流程 */ }
    }
    function collectCand() {
        if (!candTasks.length) return;
        var tasks = candTasks; candTasks = [];
        for (var ti = 0; ti < tasks.length; ti++) {
            try {
                var task = tasks[ti], u = task.u, vw = task.vw, vh = task.vh, geo = task.geo || {};
                var groups = {}, order = [], i, href, e, r, area, g;
                var all = task.hrefs || [];
                for (i = 0; i < all.length && i < CFG.CAND_SCAN_MAX + 1; i++) {
                    href = all[i];
                    if (href === u.href) {
                        r = task.ar || (geo[href] && { left: geo[href].l, top: geo[href].t, width: geo[href].w, height: geo[href].h, right: geo[href].r, bottom: geo[href].b });
                    } else {
                        e = geo[href];
                        r = e && { left: e.l, top: e.t, width: e.w, height: e.h, right: e.r, bottom: e.b };
                    }
                    if (!r || r.width <= 0 || r.height <= 0) continue;
                    if (r.right < 0 || r.left > vw || r.bottom < 0 || r.top > vh) continue;
                    var pat = (href === u.href) ? pattern(u) : (geo[href] && geo[href].pat);
                    if (!pat) continue;
                    area = r.width * r.height;
                    g = groups[href];
                    if (!g) { groups[href] = g = { area: -1, row: null }; order.push(href); }
                    if (area > g.area) {
                        g.area = area;
                        var ok = (href === u.href) ? 1 : (geo[href] && geo[href].ok ? 1 : 0);
                        var why = (href === u.href) ? '' : (geo[href] && geo[href].why || '');
                        g.row = [
                            Math.round(((r.left + r.width / 2) / vw) * 1000) / 1000,
                            Math.round(((r.top + r.height / 2) / vh) * 1000) / 1000,
                            Math.round((r.width / vw) * 1000) / 1000,
                            Math.round((r.height / vh) * 1000) / 1000,
                            pat, ok, why
                        ];
                    }
                }
                if (!groups[u.href] || order.length < 2) continue;
                var others = order.filter(function (h) { return h !== u.href; });
                for (i = others.length - 1; i > 0; i--) { var j = Math.floor(Math.random() * (i + 1)), t0 = others[i]; others[i] = others[j]; others[j] = t0; }
                others = others.slice(0, 39);
                var ci = Math.floor(Math.random() * (others.length + 1));
                others.splice(ci, 0, u.href);
                var links = others.map(function (h) { return groups[h].row; });
                var hand = '?', hold = '?';
                if (CFG.ENABLE_CTX) {
                    try { var x = inferCtx(); hand = argmax(x.hand); hold = x.hold; } catch (e2) { /* ignore */ }
                }
                var okN = 0;
                order.forEach(function (h) { if (h === u.href || (geo[h] && geo[h].ok)) okN++; });
                candQ.push({
                    t: task.t, vw: vw, vh: vh, mob: task.mob, hand: hand, hold: hold,
                    n: order.length, ok: okN, from: task.from, ci: ci, links: links
                });
            } catch (e) { /* ignore */ }
        }
        flushCand();
    }
    function flushCand() {
        if (!candQ.length) return;
        try {
            var key = CFG.CANDKEY + '::' + location.host;
            var db = gmGet(key, null);
            if (!db || !Array.isArray(db.ev)) db = { v: 1, ev: [] };
            db.v = 2;
            while (candQ.length) db.ev.push(candQ.shift());
            while (db.ev.length > CFG.CAND_MAX) db.ev.shift();
            gmSet(key, db);
        } catch (err) { candQ.length = 0; }
    }
    function flushAllQueues() { collectCand(); flushHeat(); flushCand(); flushCtx(); }

    document.addEventListener('click', onClick, true);
    document.addEventListener('auxclick', onClick, true);
    document.addEventListener('contextmenu', function (e) {
        var u = linkURL(e.target && e.target.closest && e.target.closest('a[href]'));
        if (u) neutral(u.href);
    }, true);

    function settle() {
        var miss = Object.keys(preds).filter(function (h) { return h !== clickedHref; });
        // 避免“一页多预测必然惩罚”：若本页至少命中 1 次预测，不再惩罚同页其余未点击项；
        // 若完全未命中，也只惩罚得分最高的 Top-1 预测项，避免连坐拉黑次要导航链接
        var topMiss = null;
        if (miss.length && !pageHit && clickedHref) {   // 无点击选择（关页/后退）不判负，避免标签噪声
            miss.sort(function (a, b) { return (preds[b].score || 0) - (preds[a].score || 0); });
            topMiss = miss[0];
        }
        var coldMiss = [], structMiss = [];
        if (clickedHref) {
            coldMiss = Object.keys(stats.coldInfo || {}).filter(function (h) { return h !== clickedHref; });
            structMiss = Object.keys(stats.struct || {}).filter(function (h) { return h !== clickedHref && !stats.structHit[h]; });
        }
        var prePage = scrollN, hitPage = scrollHitN;
        var fuseBlocked = Object.keys(stats.coldBlocked).length + stats.coldBlockedHit;   // v0.11.1 本页熔断被挡总数
        // v0.11 三处记账合并一次 withBrain：pagehide 时不再串行重写整站库+日志三遍。
        // 回调在重试时于新读 db 上重跑，settled[topMiss] 重复赋值无害；只有提交那次落盘。
        if (topMiss || coldMiss.length || structMiss.length || prePage > 0 || fuseBlocked > 0) {
            withBrain(function (b) {
                if (topMiss) {
                    settled[topMiss] = 1;
                    b.learn(preds[topMiss], false);
                    b.logOutcome(preds[topMiss], false, topMiss);
                }
                var topCold = coldMiss.slice().sort(function (x, y) { return (stats.coldInfo[y].score || 0) - (stats.coldInfo[x].score || 0); })[0];
                coldMiss.forEach(function (h) {
                    b.db.C.n++;   // v0.11.1 cold 熔断累计分母（miss 照记，不抑制）
                    var ci = stats.coldInfo[h];
                    b.logOutcome({ key: ci.j ? ci.j.key : 'cold', ds: ci.j ? ci.j.ds : null, sim: ci.j ? ci.j.sim : ci.score, b: ci.j ? ci.j.b : 0, score: ci.score, tier: ci.j ? ci.j.tier : '冷启动', mode: 'cold' }, false, h);
                    if (h === topCold && ci.j && ci.j.ds) b.learn(ci.j, false);
                });
                structMiss.forEach(function (h) {
                    var st = stats.struct[h];
                    b.logOutcome({
                        key: 'struct', ds: null, sim: +st.conf, b: 0, score: +st.conf,
                        tier: '结构', mode: 'struct', rel: st.rel, why: st.why, scope: 'choice'
                    }, false, h);
                });
                if (prePage > 0) b.logScrollSum(curPageHref, prePage, hitPage);
                if (fuseBlocked > 0) { b.db.C.blk += fuseBlocked; b.logColdFuse(curPageHref, fuseBlocked, stats.coldBlockedHit); }
            });
            if (brainCommitted && prePage > 0) { scrollN = 0; scrollHitN = 0; }
        }
        stats.coldInfo = {};
        stats.coldBlocked = {}; stats.coldBlockedHit = 0;
        stats.struct = {};
        stats.structHit = {};
        stats.structPending = {};   // 未发出的 pending 不进分母、不记账
        Object.keys(preds).forEach(function (h) { settled[h] = 1; delete preds[h]; });
        clickedHref = null;
    }
    function suspend() {
        // 本页已有预测命中时，不再把其余未点预测挂起等待判负
        if (pageHit) {
            Object.keys(preds).forEach(function (h) { settled[h] = 1; delete preds[h]; });
            clickedHref = null;
            return;
        }
        var items = loadP(), t = Date.now(), n = 0;
        var keys = Object.keys(preds);
        if (keys.length) {
            keys.sort(function (a, b) { return (preds[b].score || 0) - (preds[a].score || 0); });
            // 同样只保留 Top-1 待确认，其余清出 preds 防止切后台超时连坐
            var topKey = keys[0];
            items.push({ href: topKey, p: preds[topKey], at: t, sid: SID });
            n++;
            keys.forEach(function (h) { delete preds[h]; });
        }
        clickedHref = null;
        if (n) { if (items.length > 60) items = items.slice(items.length - 60); saveP(items); }
    }
    function resume() {
        var items = loadP(), t = Date.now();
        if (!items.length) return;
        var keep = [], mine = [];
        items.forEach(function (it) { if (it.sid === SID) mine.push(it); else keep.push(it); });
        if (!mine.length) return;
        var expired = [], alive = [];
        mine.forEach(function (it) {
            if (settled[it.href]) return;
            if (t - it.at >= CFG.PENDING_TTL_MS) expired.push(it); else alive.push(it);
        });
        // 过期挂起直接丢弃：切后台没回来点不等于预测错，不判负
        alive.forEach(function (it) { if (!settled[it.href]) preds[it.href] = it.p; });
        saveP(keep);
    }
    function recoverPending() {
        var items = loadP(), t = Date.now();
        if (!items.length) return;
        var expired = [], keep = [];
        items.forEach(function (it) { if (t - it.at > CFG.PENDING_TTL_MS) expired.push(it); else keep.push(it); });
        if (!expired.length) return;
        saveP(keep);   // 过期挂起只清理：无点击选择不判负
    }
    function dropMine() {
        var items = loadP(), keep = items.filter(function (it) { return it.sid !== SID; });
        if (keep.length !== items.length) saveP(keep);
    }
    function persistSwipe() {
        if (!CFG.ENABLE_CTX) return;
        try { var c = loadCtx(); c.swipe = swipeX.slice(-20); saveCtx(c); } catch (e) { /* ignore */ }
    }
    function clearCtx() {
        ctxQ.length = 0;
        gmSet(CFG.CTXKEY + '::' + location.host, ctxDefault());
        swipeX = []; tapX = []; tapY = [];
    }

    window.addEventListener('pagehide', function () {
        if (!clickedHref) ctxAfterTired();
        flushAllQueues();
        persistSwipe();
        settle();
        dropMine();
    });
    // bfcache 返回：同一 JS 上下文恢复，pagehide 已 settle 清 struct/coldInfo 但 prefetched 标记还在，
    // 不重置则 decide 守卫挡住候选重新登记，返回页的结构/冷启动 hit/miss 全漏记。按 onRoute 口径重置。
    window.addEventListener('pageshow', function (e) {
        if (!e.persisted) return;
        curPageHref = location.href;
        settled = {}; pageHit = false; clickedHref = null;
        stats.prerendered = {}; stats.prefetched = {}; stats.tapped = {}; stats.scrolled = {};
        stats.cold = {}; stats.coldInfo = {}; stats.coldTpl = {}; stats.coldBlocked = {}; stats.coldBlockedHit = 0; stats.struct = {}; stats.structHit = {}; stats.structPending = {};
        structCache = null; scrollPre = {}; scrollN = 0; scrollHitN = 0; pageUsed = 0;
        specState.prefetch = []; specState.prerender = [];
        syncSpec();
        schedule();
    });
    document.addEventListener('visibilitychange', function () {
        if (document.visibilityState === 'hidden') {
            ctxAfterTired();
            flushAllQueues();
            persistSwipe();
            stopSensors();
            suspend();
        } else {
            startSensors();
            resume();
            schedule();
        }
    });

    var lastPath = location.pathname + location.search;
    function onRoute() {
        var p = location.pathname + location.search;
        if (p === lastPath) return;
        lastPath = p;
        flushAllQueues();
        settle(); dropMine();
        curPageHref = location.href;
        settled = {}; pageHit = false;
        view();
        scheduleSpaPrice();
        stats.prerendered = {}; stats.prefetched = {}; stats.tapped = {}; stats.scrolled = {}; stats.cold = {}; stats.coldInfo = {};
        stats.struct = {}; stats.structHit = {}; stats.structPending = {}; structCache = null;
        scrollPre = {}; scrollN = 0; scrollHitN = 0; scrollRecent = []; pageNoPrerender = false; pageUsed = 0;
        specState.prefetch = []; specState.prerender = [];
        syncSpec();
        visible.forEach(function (a) { if (!a.isConnected) visible.delete(a); });
        watchAll(document);
        schedule();
        setTimeout(scrollPick, 800);
        setTimeout(refreshGeo, 500);
    }
    // 兼容油猴沙盒：优先使用原生 Navigation API 与 window.onurlchange，再用 unsafeWindow.history 兜底
    try {
        if (window.navigation && typeof window.navigation.addEventListener === 'function') {
            window.navigation.addEventListener('currententrychange', function () { setTimeout(onRoute, 0); });
        }
    } catch (e) { /* ignore */ }
    try {
        if (window.onurlchange === null) {
            window.addEventListener('urlchange', function () { setTimeout(onRoute, 0); });
        }
    } catch (e) { /* ignore */ }
    try {
        // Firefox 沙盒不能直接往 unsafeWindow.history 赋沙盒函数；只在无 Navigation/onurlchange 且非 Firefox 时兜底
        var canHijackHist = (typeof window.navigation === 'undefined') && window.onurlchange === null && (typeof exportFunction === 'undefined');
        if (canHijackHist) {
            var hist = (typeof unsafeWindow !== 'undefined' && unsafeWindow.history) ? unsafeWindow.history : history;
            ['pushState', 'replaceState'].forEach(function (m) {
                var o = hist[m];
                if (typeof o !== 'function') return;
                hist[m] = function () { var r = o.apply(this, arguments); setTimeout(onRoute, 0); return r; };
            });
        }
    } catch (e) { /* ignore */ }
    window.addEventListener('popstate', function () { ctxAfterTired(); setTimeout(onRoute, 0); });

    var canSpec = !!(window.HTMLScriptElement && HTMLScriptElement.supports && HTMLScriptElement.supports('speculationrules'));
    var LIMITS = { prerender: CFG.PRERENDER_MAX, prefetch: CFG.PREFETCH_MAX };
    if (MOB) { LIMITS.prerender = LOW_MEM ? 0 : 1; }
    if (slowNet || !canSpec) LIMITS.prerender = 0;

    var specEl = null;
    var specState = { prefetch: [], prerender: [] };
    function syncSpec() {
        if (!canSpec || !document.head) return;
        if (specEl && specEl.parentNode) specEl.parentNode.removeChild(specEl);
        specEl = document.createElement('script');
        specEl.type = 'speculationrules';
        var o = {};
        if (specState.prefetch.length) o.prefetch = [{ source: 'list', urls: specState.prefetch.slice(-30) }];
        if (specState.prerender.length) o.prerender = [{ source: 'list', urls: specState.prerender.slice(-4), eagerness: 'immediate' }];
        specEl.textContent = JSON.stringify(o);
        document.head.appendChild(specEl);
    }
    var syncTimer = 0;
    function syncSoon() {
        if (syncTimer) return;
        syncTimer = setTimeout(function () { syncTimer = 0; syncSpec(); }, 0);
    }
    var pageUsed = 0;
    function byteBudget() { return LOW_MEM ? Math.round(CFG.BUDGET_BYTES / 2) : CFG.BUDGET_BYTES; }
    function charge(href, kind, l1) {
        var bytes = priceOf(loadPrice(), pattern(new URL(href, location.href)));
        var cost = kind === 'prerender' ? bytes : Math.round(bytes * CFG.PREFETCH_COST);
        var limit = byteBudget() + (l1 ? Math.round(byteBudget() * CFG.L1_RESERVE) : 0);
        if (pageUsed + cost > limit) return false;
        pageUsed += cost;
        return true;
    }
    function prefetch(href, l1, scroll) {
        if (stats.prefetched[href] || stats.prerendered[href] || stats.tapped[href] || (stats.scrolled && stats.scrolled[href])) return false;
        // 先检查 TAP_MAX，避免超限拒发后白白扣除 pageUsed 字节预算
        if (!scroll && l1 && Object.keys(stats.tapped).length >= CFG.TAP_MAX) return false;
        if (!charge(href, 'prefetch', l1)) return false;
        if (scroll) {
            stats.scrolled = stats.scrolled || {}; stats.scrolled[href] = 1;
        } else if (l1) {
            stats.tapped[href] = 1;
        } else {
            stats.prefetched[href] = 1;
        }
        if (canSpec) { specState.prefetch.push(href); syncSoon(); }
        else { var l = document.createElement('link'); l.rel = 'prefetch'; l.href = href; document.head.appendChild(l); }
        return true;
    }
    function prerender(href) {
        if (stats.prerendered[href]) return false;
        if (!canSpec) return prefetch(href);
        if (!charge(href, 'prerender')) return false;
        stats.prerendered[href] = 1;
        specState.prerender.push(href); syncSoon();
        return true;
    }

    var visible = new Set();
    var io = new IntersectionObserver(function (ents) {
        ents.forEach(function (en) { if (en.isIntersecting) visible.add(en.target); else visible.delete(en.target); });
        schedule();
    }, { rootMargin: '100px' });
    var watched = new WeakSet();
    function watchAll(root) {
        var list = root.querySelectorAll('a[href]');
        for (var i = 0; i < list.length; i++) if (!watched.has(list[i])) { watched.add(list[i]); io.observe(list[i]); }
    }
    var timer = 0;
    function schedule() {
        if (timer) return;
        timer = setTimeout(function () { timer = 0; (window.requestIdleCallback || function (f) { setTimeout(f, 0); })(decide); }, CFG.TICK_MS);
    }

    // 冷启动结构先验：当库存尚无流程条目时，结合区域/位次与转移概率估算得分，激活冷启动预载
    function coldScore(v, p, trans, from) {
        var regP = /^(?:main|article)$/.test(v.region) ? 0.36
            : /^(?:ul|ol|table)$/.test(v.region) ? 0.24 : 0.12;
        var rkP = v.rank === 'top3' ? 0.22 : (v.rank === 'top10' ? 0.12 : 0.04);
        return Math.min(0.95, (regP + rkP) * transMul(trans, from, p));
    }

    function structDepthOKNow() {
        var vh = window.innerHeight || document.documentElement.clientHeight || 0;
        var docH = Math.max(document.documentElement.scrollHeight || 0,
            (document.body && document.body.scrollHeight) || 0);
        return structDepthOK(window.scrollY || 0, vh, docH);
    }
    // v0.11 深度门暂存的 struct next：滚过半页后由 scrollPick 补发；发出才进 stats.struct 分母
    function fireStructPending() {
        if (!CFG.ENABLE_STRUCT || !structDepthOKNow()) return;
        var sc = Object.keys(stats.struct).length;
        Object.keys(stats.structPending).forEach(function (href) {
            if (sc >= 2) return;
            var c = stats.structPending[href], u;
            try { u = new URL(href, location.href); } catch (e) { delete stats.structPending[href]; return; }
            if (!structUrlOK(u) || preds[href] || settled[href] || stats.prefetched[href] ||
                stats.prerendered[href] || stats.struct[href] || stats.tapped[href] ||
                (stats.scrolled && stats.scrolled[href])) { delete stats.structPending[href]; return; }
            if (prefetch(href)) { stats.struct[href] = c; sc++; }
            delete stats.structPending[href];
        });
    }

    function decide() {
        if (saveData || document.prerendering || document.visibilityState !== 'visible') return;
        // 在 400ms 决策时即同步评估情景，避免 800ms 的 scrollPick 滞后导致误触发 prerender
        if (CFG.ENABLE_CTX && ARM === 'A') {
            var cx = inferCtx();
            pageNoPrerender = cx.browse <= CFG.CTX_TASK;
        }
        var struct = getStructure();
        var db = load(location.host), b = new Brain(db, Date.now, HL), seen = {}, ranked = [];
        var coldQuota = coldQuotaFor(b.hasFlow());   // v0.11 不再 hasFlow 一刀切关 cold：按候选判，hasFlow 时 cold 配额 2
        var coldFused = coldFuseCheck(b.db.C, Date.now());
        if (coldFused && !(b.db.C.fuseUntil > Date.now())) {
            // 新触发：锁存 7 天 + 计数清零开新纪元，落盘（只在触发这一轮写一次）
            withBrain(function (b2) {
                if (coldFuseCheck(b2.db.C, Date.now()) && !(b2.db.C.fuseUntil > Date.now())) {
                    b2.db.C.fuseUntil = Date.now() + COLD_FUSE_MS; b2.db.C.n = 0; b2.db.C.hit = 0;
                }
            });
        }
        var from = FROM(), trans = loadTrans(), price = loadPrice();
        if (struct) {
            // 跨轮统计本页已占结构名额与是否已存在 next，防二次 decide 漏放 prev 或超额
            var sc = Object.keys(stats.struct).length, hasStructNext = false;
            Object.keys(stats.struct).forEach(function (k) {
                if (stats.struct[k] && stats.struct[k].rel === 'next') hasStructNext = true;
            });
            Object.keys(stats.structPending).forEach(function (k) {
                if (stats.structPending[k] && stats.structPending[k].rel === 'next') hasStructNext = true;
            });
            struct.candidates.forEach(function (c) {
                if (sc >= 2 || c.conf < CFG.STRUCT_CONF_MIN) return;
                if (c.rel === 'prev' && hasStructNext) return;
                var u;
                try { u = new URL(c.href, location.href); } catch (e) { return; }
                if (!structUrlOK(u)) return;
                if (preds[u.href] || settled[u.href] || stats.prefetched[u.href] || stats.prerendered[u.href] || stats.struct[u.href] || stats.tapped[u.href] || (stats.scrolled && stats.scrolled[u.href])) return;
                // v0.11 rel-next/分页下一页深度门：没滚过半页先暂存（不占名额、不进分母），scrollPick 补发；prev 照发但仍被 next（含暂存）挡
                if (c.rel === 'next' && (c.why === 'rel-next' || c.why === 'pagination') && !structDepthOKNow()) {
                    stats.structPending[u.href] = c; hasStructNext = true; return;
                }
                if (prefetch(u.href)) { stats.struct[u.href] = c; delete stats.structPending[u.href]; sc++; if (c.rel === 'next') hasStructNext = true; }
            });
        }
        visible.forEach(function (a) {
            var u = linkURL(a);
            if (!u || seen[u.href]) return;
            seen[u.href] = 1;
            var flow = b.isFlow(u.href);
            var v = vecOf(a, u), p = pattern(u), j = b.judge(v, u.href);
            if (j && j.score >= db.th.prefetch) {
                var fs = Math.min(1, j.score * transMul(trans, from, p));
                ranked.push({ href: u.href, j: j, score: fs, cold: !flow, bytes: priceOf(price, p) });
            } else if (!flow) {
                var cs = coldScore(v, p, trans, from);
                if (cs >= Math.max(CFG.COLD_MIN, db.th.prefetch)) {
                    ranked.push({ href: u.href, j: null, score: cs, cold: true, bytes: priceOf(price, p) });
                }
            }
        });
        ranked.sort(function (x, y) { return y.score - x.score; });
        var pr = Object.keys(stats.prerendered).length, pf = Object.keys(stats.prefetched).length;
        var coldUsed = Object.keys(stats.coldInfo).length;   // 跨 decide 轮累计 cold 已占配额
        var prMax = pageNoPrerender ? 0 : LIMITS.prerender;
        var budget = LIMITS.prerender + LIMITS.prefetch;
        ranked.forEach(function (r) {
            var href = r.href;
            // 已被 struct 接管的链接不再并入 flow/cold，避免重复预载与双份日志记账
            if (preds[href] || settled[href] || stats.struct[href]) return;
            if (r.cold) {
                if (coldFused && r.score < 0.5) { stats.coldBlocked[href] = r.score; return; }   // v0.11.1 熔断锁存期只放行 sim≥0.5，被挡记账
                var tpl = pathTpl(new URL(href).pathname);
                if ((stats.coldTpl[tpl] || 0) >= 2) return;   // v0.11.1 同路径模板每页限额 2（ranked 已按分排序，留前 2）
                if (coldUsed < coldQuota && pf < LIMITS.prefetch && prefetch(href)) { pf++; coldUsed++; stats.coldTpl[tpl] = (stats.coldTpl[tpl] || 0) + 1; stats.cold[href] = 1; stats.coldInfo[href] = { score: r.score, j: r.j }; }
                return;
            }
            var hot = r.score >= db.th.prerender && r.j.tier !== '候选';
            if (hot && prMax > 0 && pr < prMax && !stats.prerendered[href]) {
                if (prerender(href)) { pr++; preds[href] = r.j; }
                else if (pf < LIMITS.prefetch && !stats.prefetched[href] && prefetch(href)) { pf++; preds[href] = r.j; }
            } else if (pf < LIMITS.prefetch && !stats.prefetched[href] && !stats.prerendered[href] && prefetch(href)) {
                pf++; preds[href] = r.j;
            } else if ((stats.prerendered[href] || stats.prefetched[href] || stats.tapped[href]) && Object.keys(preds).length < budget) {
                preds[href] = r.j;
            }
        });
    }

    var scrollPre = {}, scrollN = 0, lastY = window.scrollY || 0, dir = 1, idleTimer = 0, scrollRecent = [], pageNoPrerender = false;
    var PICK = (LOW_MEM || slowNet) ? 1 : CFG.SCROLL_PICK;
    function onScroll() {
        var y = window.scrollY || 0;
        if (Math.abs(y - lastY) > 4) { dir = y > lastY ? 1 : -1; lastY = y; }
        scrollRecent.push(Date.now());
        if (scrollRecent.length > 80) scrollRecent = scrollRecent.slice(-80);
        clearTimeout(idleTimer);
        idleTimer = setTimeout(scrollPick, CFG.SCROLL_IDLE_MS);
    }
    function scrollPick() {
        refreshGeo();   // 停滚时刷新可见几何快照，供候选集采集
        if (saveData || document.prerendering || document.visibilityState !== 'visible') return;
        fireStructPending();   // v0.11 滚过半页补发暂存的 struct next（与 scroll 熔断无关）
        var vh = window.innerHeight || document.documentElement.clientHeight, target = vh * (0.5 + 0.15 * dir);
        var vw = window.innerWidth || document.documentElement.clientWidth || 1, tx = null, band = false;
        if (CFG.ENABLE_CTX && ARM === 'A') {
            pageNoPrerender = false;
            var cx = inferCtx();
            if (cx.browse >= CFG.CTX_BROWSE) {
                var hold = cx.hold;
                tx = vw * (hold === 'l' ? 0.35 : hold === 'r' ? 0.65 : 0.5);
                target = vh * (0.42 + 0.05 * dir);
                band = true;
                pageNoPrerender = false;
            } else if (cx.browse <= CFG.CTX_TASK) {
                tx = vw * 0.5;
                target = vh * 0.5;
                pageNoPrerender = true;
            }
        }
        var db = load(location.host), b = new Brain(db, Date.now, HL), cand = [], seen = {};
        var cap = scrollCap(b.db.S);   // v0.11 单页上限 8，低精度站熔断降额/停发
        if (scrollN >= cap) return;
        visible.forEach(function (a) {
            var u = linkURL(a);
            if (!u || seen[u.href] || scrollPre[u.href] || b.isFlow(u.href)) return;
            if (stats.prefetched[u.href] || stats.prerendered[u.href] || stats.tapped[u.href] || (stats.scrolled && stats.scrolled[u.href])) return;
            seen[u.href] = 1;
            var r = a.getBoundingClientRect();
            if (r.bottom < 0 || r.top > vh || r.width < 8 || r.height < 8) return;
            var cy = (r.top + r.bottom) / 2;
            if (band && (cy < vh * 0.15 || cy > vh * 0.85)) return;
            var dy = Math.abs(cy - target), dx = tx === null ? 0 : Math.abs((r.left + r.right) / 2 - tx);
            cand.push({ href: u.href, d: Math.sqrt(dy * dy + 0.36 * dx * dx) });
        });
        cand.sort(function (x, y) { return x.d - y.d; });
        var got = 0;
        for (var i = 0; i < cand.length && got < PICK && scrollN < cap; i++) {
            var h = cand[i].href;
            if (prefetch(h, false, true)) { scrollPre[h] = 1; got++; scrollN++; }
        }
        if (got) { withBrain(function (b2) { b2.db.S.pre += got; }); if (CFG.ENABLE_CTX) ctxStat({ pre: got }); }
    }
    window.addEventListener('scroll', onScroll, { passive: true });
    setTimeout(scrollPick, 800);
    setTimeout(refreshGeo, 800);

    // L1 兜底：手指按住链接不动 120ms 才预取；滑动取消；快速轻点在 touchend 补一次
    var tapTimer = 0, tapPoint = null;
    function tapClear() { clearTimeout(tapTimer); tapPoint = null; }
    function onTouchStart(e) {
        var t = e.touches && e.touches[0];
        if (t && e.touches.length === 1) swipeCur = { x: [], x0: t.clientX, y0: t.clientY, lastX: t.clientX, t: Date.now() };
        if (saveData) return;
        var a = e.target && e.target.closest && e.target.closest('a[href]');
        if (!t || !a) return;
        tapPoint = { a: a, x: t.clientX, y: t.clientY };
        clearTimeout(tapTimer);
        tapTimer = setTimeout(function () {
            var p = tapPoint; tapPoint = null;
            if (!p) return;
            var u = linkURL(p.a);
            if (u) prefetch(u.href, true);
        }, 120);
    }
    function onTouchMove(e) {
        var t = e.touches && e.touches[0];
        if (t && swipeCur && e.touches.length === 1) {
            if (Math.abs(t.clientX - swipeCur.lastX) > 8 || Date.now() - swipeCur.t > 120) {
                swipeCur.lastX = t.clientX; swipeCur.t = Date.now();
                var vw = window.innerWidth || 1;
                pushCap(swipeCur.x, Math.max(0, Math.min(1, t.clientX / vw)), 40);
            }
        }
        if (!tapPoint || !t) return;
        if (Math.abs(t.clientX - tapPoint.x) > 12 || Math.abs(t.clientY - tapPoint.y) > 12) tapClear();
    }
    function commitSwipe(e) {
        if (!swipeCur) return;
        var t = e && e.changedTouches && e.changedTouches[0];
        var dx = t ? Math.abs(t.clientX - swipeCur.x0) : 0;
        var dy = t ? Math.abs(t.clientY - swipeCur.y0) : 0;
        if (swipeCur.x.length >= 2 && dx + dy > 20) {
            var vw = window.innerWidth || 1;
            var x0 = Math.max(0, Math.min(1, swipeCur.x0 / vw));
            var x1 = Math.max(0, Math.min(1, (t ? t.clientX : swipeCur.x0) / vw));
            pushCap(swipeX, { m: mean(swipeCur.x), x0: x0, span: Math.abs(x1 - x0), t: Date.now() }, 20);
        }
        swipeCur = null;
    }
    function onTouchEnd(e) {
        commitSwipe(e);
        var p = tapPoint;
        if (p) { var u = linkURL(p.a); if (u) prefetch(u.href, true); }
        tapClear();
    }
    function onTouchCancel() { swipeCur = null; tapClear(); }
    document.addEventListener('touchstart', onTouchStart, { capture: true, passive: true });
    document.addEventListener('touchmove', onTouchMove, { capture: true, passive: true });
    document.addEventListener('touchend', onTouchEnd, true);
    document.addEventListener('touchcancel', onTouchCancel, true);
    if (!MOB) {
        document.addEventListener('mousedown', function (e) {
            if (saveData || e.button !== 0) return;
            var u = linkURL(e.target && e.target.closest && e.target.closest('a[href]'));
            if (u) prefetch(u.href, true);
        }, true);
    }

    watchAll(document);
    new MutationObserver(function (ms) {
        var changed = false;
        for (var i = 0; i < ms.length; i++) for (var j = 0; j < ms[i].addedNodes.length; j++) {
            var n = ms[i].addedNodes[j];
            if (n.nodeType !== 1) continue;
            if (n.matches && n.matches('a[href]')) { if (!watched.has(n)) { watched.add(n); io.observe(n); changed = true; } }
            else if (n.querySelector && n.querySelector('a[href]')) { watchAll(n); changed = true; }
        }
        if (changed) scheduleGeo();   // DOM 增删链接后刷新候选快照
    }).observe(document.documentElement, { childList: true, subtree: true });

    /* ---------------- 文件导出 / 经验库备份恢复 ---------------- */
    function localDay(d) {
        d = d || new Date();
        var p = function (n) { return (n < 10 ? '0' : '') + n; };
        return d.getFullYear() + '-' + p(d.getMonth() + 1) + '-' + p(d.getDate());
    }
    function downloadText(text, name, type) {
        var blob = new Blob([text], { type: type || 'application/json' });
        var a = document.createElement('a');
        a.href = URL.createObjectURL(blob);
        a.download = name;
        document.body.appendChild(a); a.click(); a.remove();
        setTimeout(function () { try { URL.revokeObjectURL(a.href); } catch (e) { /* ignore */ } }, 1000);
    }

    function backupAll() {
        flushAllQueues();
        var hosts = gmGet(CFG.SITESKEY, []);
        if (!Array.isArray(hosts)) hosts = [];
        hosts = hosts.slice();
        if (hosts.indexOf(location.host) < 0) hosts.push(location.host);
        var out = { format: 'pp5-backup', version: 4, exportedAt: new Date().toISOString(), sites: {}, heat: {}, ctx: {}, trans: {}, price: {}, cand: {} };
        hosts.forEach(function (h) {
            if (!h || !safeKey(h)) return;
            var db = load(h);
            var hh = gmGet(CFG.HEATKEY + '::' + h, null), cc = gmGet(CFG.CTXKEY + '::' + h, null);
            var tr = loadTrans(h), pr = loadPrice(h);
            var cd = gmGet(CFG.CANDKEY + '::' + h, null);
            if (hh && hh.n) out.heat[h] = hh;
            if (cc && cc.cv === 1) out.ctx[h] = cc;
            if (tr && Object.keys(tr).length) out.trans[h] = tr;
            if (pr && Object.keys(pr).length) out.price[h] = pr;
            if (cd && Array.isArray(cd.ev) && cd.ev.length) out.cand[h] = cd;
            if (!db) return;
            var hasE = db.E && Object.keys(db.E).length;
            var hasU = db.U && Object.keys(db.U).length;
            var hasS = db.S && (num(db.S.pre) || num(db.S.click));
            if (!hasE && !hasU && !hasS) return;
            out.sites[h] = db;
        });
        return JSON.stringify(out);
    }

    function importBackup(text) {
        var data;
        try { data = JSON.parse(String(text)); } catch (e) { return { ok: false, error: 'JSON 解析失败' }; }
        if (!data || data.format !== 'pp5-backup' || !data.sites || typeof data.sites !== 'object') {
            return { ok: false, error: '不是有效的经验库备份' };
        }
        var hosts = Object.keys(data.sites).filter(function (h) { return h && safeKey(h); });
        var entries = 0;
        ['heat', 'ctx'].forEach(function (kind) {
            var src = data[kind];
            if (!src || typeof src !== 'object') return;
            var key = kind === 'heat' ? CFG.HEATKEY : CFG.CTXKEY;
            var size = function (o) { if (!o) return -1; return kind === 'heat' ? num(o.n) : num(o.W && o.W.click) + num(o.A && o.A.click) + num(o.B && o.B.click) + num(o.agree && o.agree.n); };
            Object.keys(src).forEach(function (h) {
                if (!h || !safeKey(h) || !src[h] || typeof src[h] !== 'object') return;
                var cur = gmGet(key + '::' + h, null);
                if (size(src[h]) > size(cur)) { gmSet(key + '::' + h, src[h]); registerSite(h); }
            });
        });
        ['trans', 'price'].forEach(function (kind) {
            var src = data[kind];
            if (!src || typeof src !== 'object') return;
            var key = kind === 'trans' ? CFG.TRANSKEY : CFG.PRICEKEY;
            var merge = kind === 'trans' ? mergeTrans : mergePrice;
            Object.keys(src).forEach(function (h) {
                if (!h || !safeKey(h) || !src[h] || typeof src[h] !== 'object') return;
                gmSet(key + '::' + h, merge(gmGet(key + '::' + h, {}), src[h]));
                registerSite(h);
            });
        });
        if (data.cand && typeof data.cand === 'object') {
            Object.keys(data.cand).forEach(function (h) {
                if (!h || !safeKey(h) || !data.cand[h] || !Array.isArray(data.cand[h].ev)) return;
                var cur = gmGet(CFG.CANDKEY + '::' + h, null);
                if (!cur || !Array.isArray(cur.ev)) cur = { v: 2, ev: [] };
                var seen = {};
                var ckey = function (e) { return e.t + ':' + e.ci + ':' + (e.from || ''); };
                cur.ev.forEach(function (e) { if (e) seen[ckey(e)] = 1; });
                data.cand[h].ev.forEach(function (e) { if (e && !seen[ckey(e)]) cur.ev.push(e); });
                cur.ev.sort(function (x, y) { return (x.t || 0) - (y.t || 0); });
                while (cur.ev.length > CFG.CAND_MAX) cur.ev.shift();
                gmSet(CFG.CANDKEY + '::' + h, cur);
                registerSite(h);
            });
        }
        hosts.forEach(function (h) {
            var inc = data.sites[h];
            if (!inc || typeof inc !== 'object') return;
            var merged = mergeDb(load(h), inc);
            gmSet(siteKey(h), merged);
            registerSite(h);
            entries += Object.keys(merged.E).length;
        });
        return { ok: true, sites: hosts.length, entries: entries };
    }

    function exportLog() {
        var all = getLog();
        if (!all.length) { alert('暂无反馈日志'); return 0; }
        var rows = all.slice();
        var ids = {};
        rows.forEach(function (r) { if (r.id) ids[r.id] = 1; });
        var day = localDay();
        var lines = rows.map(function (r) {
            var host = '', path = r.href;
            try { var u = new URL(r.href); host = u.host; path = u.pathname + u.search; } catch (e) { /* ignore */ }
            var mode = r.mode || 'flow';
            return JSON.stringify({
                id: r.id || null, date: new Date(r.t).toISOString(), sentence: host + ' ' + path, situation: '预载', mode: mode,
                base: mode === 'scroll' ? '滚动预取' : (mode === 'scrollsum' ? '滚动汇总' : (mode === 'coldfuse' ? 'cold熔断被挡' : (r.tier + ' ' + r.score))),
                base_src: '行为', ring: 'L4', layer: 'L4',
                verdict: (mode === 'scrollsum' || mode === 'coldfuse') ? '汇总' : (r.hit ? '胜' : '负'), filter: '不触发：行为日志', site: host,
                vec: r.key || null, ds: r.ds || null, sim: r.sim === undefined ? null : r.sim,
                bright: r.b === undefined ? null : r.b, W: r.W || null, th: r.th || null,
                pre: r.pre === undefined ? null : r.pre,
                act: r.act || null, rank: r.rank === undefined ? null : r.rank,
                batch: r.batch || null, ms: r.ms === undefined ? null : r.ms,
                rel: r.rel || null, why: r.why || null, scope: r.scope || null,
                prePage: r.prePage === undefined ? null : r.prePage,
                hitPage: r.hitPage === undefined ? null : r.hitPage,
                missPage: r.missPage === undefined ? null : r.missPage,
            });
        });
        gmSet(CFG.LASTKEY, { at: Date.now(), day: day, rows: rows });
        downloadText(lines.join('\n') + '\n', 'pp5-' + day + '.jsonl', 'application/x-ndjson');
        var dropped = 0;
        var wrote = mutate(CFG.LOGKEY, function (cur) {
            cur = Array.isArray(cur) ? cur : [];
            var keep = [];
            dropped = 0;
            cur.forEach(function (r, i) {
                if (r.id) { if (ids[r.id]) { dropped++; return; } }
                else if (i < rows.length) { dropped++; return; }
                keep.push(r);
            });
            return keep;
        });
        if (wrote === null) return -1;   // v0.9.5 写入撞车未落盘：已下载文件但日志未删，下次导出会重复（按 id 去重即可）
        return dropped;
    }

    function restoreLastExport() {
        var last = gmGet(CFG.LASTKEY, null);
        if (!last || !Array.isArray(last.rows) || !last.rows.length) return -1;
        var addCount = 0;
        var wrote = mutate(CFG.LOGKEY, function (cur) {
            cur = Array.isArray(cur) ? cur : [];
            var seen = {};
            cur.forEach(function (r) { if (r.id) seen[r.id] = 1; });
            var add = last.rows.filter(function (r) { return !r.id || !seen[r.id]; });
            addCount = add.length;
            if (!add.length) return cur;
            var merged = add.concat(cur);
            if (merged.length > CFG.LOG_MAX) merged = merged.slice(merged.length - CFG.LOG_MAX);
            return merged;
        });
        if (wrote === null) return -2;   // v0.9.5 写入撞车未落盘
        return addCount;
    }

    function backupMenu() {
        downloadText(backupAll(), 'pp5-exp-' + localDay() + '.json', 'application/json');
    }

    function exportCand() {
        collectCand(); flushCand();
        var d = loadCand();
        if (!d || !d.ev.length) { alert('暂无候选集登记'); return 0; }
        downloadText(JSON.stringify(d), 'pp5-cand-' + localDay() + '.json', 'application/json');
        return d.ev.length;
    }
    function exportAllCand() {
        collectCand(); flushCand();
        var hosts = gmGet(CFG.SITESKEY, []);
        if (!Array.isArray(hosts)) hosts = [];
        if (hosts.indexOf(location.host) < 0) hosts.push(location.host);
        var sites = {}, count = 0;
        hosts.forEach(function (h) {
            if (!h || !safeKey(h)) return;
            var d = loadCand(h);
            if (d && d.ev.length) { sites[h] = d; count += d.ev.length; }
        });
        if (!count) { alert('暂无候选集登记'); return 0; }
        downloadText(JSON.stringify({ format: 'pp5-cand', version: 1, exportedAt: new Date().toISOString(), sites: sites }), 'pp5-cand-all-' + localDay() + '.json', 'application/json');
        return count;
    }

    function importMenu() {
        var inp = document.createElement('input');
        inp.type = 'file';
        inp.accept = '.json,application/json';
        inp.style.display = 'none';
        document.body.appendChild(inp);
        inp.addEventListener('change', function () {
            var f = inp.files && inp.files[0];
            if (!f) { inp.remove(); return; }
            var rd = new FileReader();
            rd.onload = function () {
                var r = importBackup(String(rd.result));
                alert(r.ok ? ('已恢复 ' + r.sites + ' 个站点，共 ' + r.entries + ' 条经验') : ('恢复失败：' + r.error));
                inp.remove();
            };
            rd.onerror = function () { alert('读取备份文件失败'); inp.remove(); };
            rd.readAsText(f);
        });
        inp.click();
    }

    var pub = {
        speculation: canSpec, mobile: MOB, limits: LIMITS, stats: stats, preds: preds,
        report: function () {
            flushAllQueues();
            var db = load(location.host), b = new Brain(db, Date.now, HL);
            var top = Object.keys(db.E).map(function (k) { var e = db.E[k], br = b.bright(e); return [k, +br.toFixed(2), b.tier(e, br), 'C' + e.confirm + '/X' + (+e.correct.toFixed(1))]; })
                .sort(function (x, y) { return y[1] - x[1]; }).slice(0, 10);
            var sites = gmGet(CFG.SITESKEY, []);
            return {
                站点: location.host, 已登记站点: Array.isArray(sites) ? sites.length : 0,
                本页命中预载: stats.served, 移动端: MOB, 预载上限: LIMITS,
                轻触预取: Object.keys(stats.tapped).length, 冷启动预取: Object.keys(stats.cold).length, 待恢复: loadP().length,
                流程网址: Object.keys(db.U || {}).filter(function (h) { return b.isFlow(h); }).length,
                转移表: (function (t) {
                    var ks = Object.keys(t || {}), entries = 0;
                    ks.forEach(function (k) { entries += Object.keys(t[k].c || {}).length; });
                    return { 来源路径型: ks.length, 转移条目: entries };
                })(loadTrans()),
                字节预算: { 单页上限KB: Math.round(CFG.BUDGET_BYTES / 1024), 默认页KB: Math.round(CFG.DEFAULT_BYTES / 1024), 已学页型: Object.keys(loadPrice()).length, 本页已花KB: Math.round(pageUsed / 1024) },
                候选集: (function (d) {
                    return d ? { 事件数: d.ev.length, 最近: d.ev.length ? new Date(d.ev[d.ev.length - 1].t).toISOString() : null } : null;
                })(loadCand()),
                结构: (function (s) {
                    if (!CFG.ENABLE_STRUCT) return null;
                    if (!s) return { 可用: false };
                    return {
                        可用: true, 页面类型: s.pageType, 候选数: s.candidates.length,
                        本页预取: Object.keys(stats.struct).length, 本页命中: Object.keys(stats.structHit).length,
                        解析缺口: s.complete.gaps
                    };
                })(getStructure()),
                滚动模式: {
                    本页预取: scrollN, 累计预取: db.S.pre, 点击: db.S.click, 命中: db.S.hit,
                    点击覆盖率: db.S.click ? +(db.S.hit / db.S.click).toFixed(2) : null,
                    预取命中率: db.S.pre ? +(db.S.hit / db.S.pre).toFixed(2) : null,
                },
                点击登记: (function (h) {
                    if (!h) return null;
                    var rows = function (g) { var out = [], r, c, s; for (r = 0; r < 4; r++) { s = 0; for (c = 0; c < 4; c++) s += g[r * 4 + c] || 0; out.push(s); } return out; };
                    return {
                        次数: h.n, 列数分布: h.colN, 列点击: h.col, 左右: h.side, 例外: h.ex, 网格行: rows(h.grid),
                        用手机: { 次数: h.mode.task.n, 网格行: rows(h.mode.task.grid), 例外: h.mode.task.ex },
                        刷手机: { 次数: h.mode.leisure.n, 网格行: rows(h.mode.leisure.grid), 例外: h.mode.leisure.ex },
                        上下文: h.ctx,
                    };
                })(loadHeat()),
                维度权重: db.W, 门槛: db.th, 近期: db.hist, 日志行: getLog().length, 库前十: top,
            };
        },
        reset: function () { gmSet(siteKey(location.host), {}); gmSet(pkey(location.host), []); },
        clearLog: function () { gmSet(CFG.LOGKEY, []); },
        exportLog: exportLog,
        restoreLastExport: restoreLastExport,
        backup: backupAll,
        importBackup: importBackup,
        heat: function () { flushHeat(); return loadHeat(); },
        ctx: ctxReport,
        tag: ctxTag,
        sensors: requestSensors,
        clearCtx: clearCtx,
        cand: function (host) { collectCand(); flushCand(); return loadCand(host); },
        exportCand: exportCand,
        exportAllCand: exportAllCand,
        clearHeat: function () { heatQ.length = 0; gmSet(CFG.HEATKEY + '::' + location.host, heatDefault()); },
    };
    window.__pp = pub;
    // v0.8.7：默认不向页面暴露任何行为数据；只有 DEBUG 时才暴露只读 report
    try {
        if (CFG.DEBUG && typeof unsafeWindow !== 'undefined' && unsafeWindow !== window && !unsafeWindow.__pp) {
            unsafeWindow.__pp = { report: function () { return pub.report(); } };
        }
    } catch (e) { /* ignore */ }

    // v0.10.0：菜单精简 18→8，同类操作合并为一个入口
    function statusSummary() {
        var r = pub.report(), c = pub.ctx(), h = pub.heat();
        var db = load(location.host);
        return {
            站点: r.站点,
            本页: { 命中预载: r.本页命中预载, 滚动预取: r.滚动模式.本页预取, 轻触预取: r.轻触预取, 冷启动预取: r.冷启动预取 },
            滚动: { 累计预取: r.滚动模式.累计预取, 点击: r.滚动模式.点击, 命中: r.滚动模式.命中, 预取命中率: r.滚动模式.预取命中率 },
            日志行: r.日志行,
            开关: { 结构模块: CFG.ENABLE_STRUCT, 实验采集: CFG.ENABLE_HEAT && CFG.ENABLE_CAND && CFG.ENABLE_CTX },
            结构: r.结构,
            经验库: { 条目: Object.keys(db.E || {}).length, 维度权重: r.维度权重, 门槛: r.门槛 },
            情景: c ? { 阶段: c.阶段, 当前判断: c.当前判断 } : null,
            热区: h ? { 次数: h.n } : null,
        };
    }
    function exportCenter() {
        var v = prompt('导出内容：\n1 = 今日反馈日志\n2 = 本站候选集\n3 = 全部候选集', '1');
        if (v === '1') { if (exportLog() === -1) alert('已下载，但日志删除时撞车未落盘，下次导出会含重复行（按 id 去重）'); }
        else if (v === '2') exportCand();
        else if (v === '3') exportAllCand();
    }
    function restoreCenter() {
        var v = prompt('恢复内容：\n1 = 上次导出的日志\n2 = 经验库备份文件', '1');
        if (v === '1') {
            var n = restoreLastExport();
            alert(n === -2 ? '写入撞车（别的分页正在写），请稍后重试' : n < 0 ? '没有上次导出备份' : (n === 0 ? '上次导出的行都还在日志里' : '已恢复 ' + n + ' 行到日志'));
        } else if (v === '2') importMenu();
    }
    function toggleStruct() {
        CFG.ENABLE_STRUCT = !CFG.ENABLE_STRUCT; saveFlags(); structCache = null;
        alert('结构模块已' + (CFG.ENABLE_STRUCT ? '开启' : '关闭') + '，刷新页面后生效');
    }
    function toggleCollect() {
        var on = !(CFG.ENABLE_HEAT && CFG.ENABLE_CAND && CFG.ENABLE_CTX);
        CFG.ENABLE_HEAT = CFG.ENABLE_CAND = CFG.ENABLE_CTX = on; saveFlags();
        if (on) {
            var needPerm = (window.DeviceOrientationEvent && typeof window.DeviceOrientationEvent.requestPermission === 'function') ||
                (window.DeviceMotionEvent && typeof window.DeviceMotionEvent.requestPermission === 'function');
            if (needPerm) requestSensors(); else startSensors();
        } else stopSensors();
        alert('实验采集（热区/候选/情景）已' + (on ? '开启' : '关闭') + '，刷新页面后生效');
    }
    function markCtxMenu() {
        var v = prompt('标注当前状态：\n1 = 我在刷手机\n2 = 我在用手机', '1');
        if (v === '1') { var x = ctxTag('browse'); alert('已记“刷”，此刻判断刷手机概率 ' + x.browse); }
        else if (v === '2') { var y = ctxTag('task'); alert('已记“用”，此刻刷手机概率 ' + y.browse); }
    }
    function clearSiteData() {
        if (!confirm('将清空 ' + location.host + ' 的学习库、情景、候选与热区登记，不可恢复，继续？')) return;
        pub.reset(); clearCtx(); pub.clearHeat();
        gmSet(CFG.CANDKEY + '::' + location.host, null);
        alert('已清理 ' + location.host);
    }

    try {
        if (typeof GM_registerMenuCommand === 'function') {
            GM_registerMenuCommand('① 查看状态', function () { alert(JSON.stringify(statusSummary(), null, 2)); });
            GM_registerMenuCommand('② 导出数据', exportCenter);
            GM_registerMenuCommand('③ 备份数据', backupMenu);
            GM_registerMenuCommand('④ 恢复数据', restoreCenter);
            GM_registerMenuCommand('⑤ 结构模块：当前' + (CFG.ENABLE_STRUCT ? '开' : '关') + '（点按切换）', toggleStruct);
            GM_registerMenuCommand('⑥ 实验采集：当前' + ((CFG.ENABLE_HEAT && CFG.ENABLE_CAND && CFG.ENABLE_CTX) ? '开' : '关') + '（点按切换）', toggleCollect);
            GM_registerMenuCommand('⑦ 标注：刷/用手机', markCtxMenu);
            GM_registerMenuCommand('⑧ 清理本站数据', clearSiteData);
        }
    } catch (e) { /* ignore */ }
})();
