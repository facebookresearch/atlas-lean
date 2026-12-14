/* Whole-project map (prototype).
 *
 * One continuous map of the whole project. Regions hold the mathematical parts inside them, and parts hold their
 * results; zooming in opens a part in place, so its boundary and its neighbours stay on screen. Data arrives one level
 * at a time from map/data/: index.json (regions), parts/<shard>.json (a part's children, and its results when
 * it holds them), search.json (titles and Lean names, loaded on first search, and with "moved" where old addresses
 * went) and relations.json (every result's uses, loaded when a result's local graph first opens).
 *
 * Geometry comes from window.AutoformMapLayout (project-map-layout.js, shipped ahead of this file): world units are
 * stage pixels at the opening pose, a part's children are packed when its file loads, prerequisites come first, and
 * routes run only through the gaps between boxes. A result's local graph, what it builds on, comes from
 * window.AutoformLocalGraph (project-map-local.js, shipped ahead of this file too). This file is the controller: camera,
 * drawing, search, selection, history and the reading pane.
 */
(function () {
  "use strict";

  var host = document.querySelector("[data-project-map]");
  // A book page loads this script and names the search index beside the map's data in data-whole-map: the map makes
  // its own host in the book's stage.
  var bookHost = !host && document.querySelector("[data-whole-map]"), bookStage = bookHost && bookHost.querySelector(".bp-dag-stage");
  if (bookStage) {
    host = document.createElement("div"); host.className = "bp-whole-map";
    host.setAttribute("data-project-map", ""); host.setAttribute("data-embedded", ""); host.setAttribute("data-routes", bookHost.dataset.wholeMap);
    bookStage.appendChild(host);
  }
  if (!host || host.dataset.pmMounted) return;
  host.dataset.pmMounted = "1";
  var L = window.AutoformMapLayout, LG = window.AutoformLocalGraph;
  // Inside a book page the map draws in the book's stage. The book has the outline, search, trail and reading pane and
  // owns the address and history: the map tells it which result or part was picked, with an "autoform-map-select" event
  // from the host, and follows the book's host (`book`): data-map-start names the page's node or scope, and
  // data-map-statuses the statuses its filter shows. The map's data and style sit beside the search index (data-routes).
  var embedded = host.hasAttribute("data-embedded"), fromBook = null;
  var book = embedded && host.parentNode && host.parentNode.closest("[data-catalog-src]") || host;

  var routeBase = new URL(host.getAttribute("data-routes") || "dependencies/index.json", location.href);
  var mapBase = new URL(host.getAttribute("data-map") || (embedded ? new URL("map/data/", routeBase).href : "data/"), location.href);
  // Embedded, the map waits for its stylesheet, so it packs for the styled stage, and stays hidden until its first view is
  // drawn (painted), so the book never shows it unstyled or on its way to the page's place.
  var styled = Promise.resolve();
  if (embedded) {
    var style = document.createElement("link"); style.rel = "stylesheet"; style.href = new URL("../stylesheets/project-map.css", routeBase).href;
    host.style.visibility = "hidden";
    styled = new Promise(function (resolve) { style.onload = style.onerror = resolve; });
    document.head.appendChild(style);
  }
  // In the book the first view is drawn at once where the page is, not flown to from the whole project, and only then
  // shown; the book drops its loading notice when the host says so.
  var unpainted = embedded;
  function painted() {
    if (!unpainted) return;
    unpainted = false; host.style.visibility = "";
    host.dispatchEvent(new CustomEvent("autoform-map-shown", {bubbles: true}));
  }
  // Render writes on the book's host the page's place (data-map-path-for) and the map's chain of parts down to the part
  // the map opens for it, each with its file (data-map-path, [part, file] rows), so the first view needs no search
  // (hinted, below). It is checked as it is used: an old page served with new map files takes the usual path.
  var mapPath = embedded ? readMapPath() : null, holdLoads = false, hintRun = 0;
  function readMapPath() {
    try {
      var rows = JSON.parse(book.getAttribute("data-map-path") || "[]"), place = book.getAttribute("data-map-path-for");
      var whole = place && Array.isArray(rows) && rows.length && rows.every(function (row) {
        return Array.isArray(row) && typeof row[0] === "string" && /^[0-9a-f]{2}\.json$/.test(row[1]);
      });
      // The chain ends at the place or at the part around it, whose id the place's id extends.
      var last = whole && rows[rows.length - 1][0];
      return whole && (last === place || place.indexOf(last + "/") === 0) ? {place: place, rows: rows} : null;
    } catch (_e) { return null; }
  }
  var reduceMotion = window.matchMedia && matchMedia("(prefers-reduced-motion: reduce)").matches;
  var SVGNS = "http://www.w3.org/2000/svg";
  var ROOT = "#root";
  var RETRY_MS = 5000;              // a part whose file failed to load is asked for again on its own after this long
  var OPEN_W = 140, OPEN_H = 90;   // a part shows its children (as tiles at first) once its box is this big on screen (px)
  var LABEL_MIN_W = 60;            // boxes narrower than this on screen never get a label
  var KID_LABEL_W = 90;            // a part with parts inside opens once its median child is this wide on screen (px)
  var CARD_TEXT_W = 120;           // result cards carry their titles, and their links, once this wide on screen (px)
  var COMPACT_EM = 7.3, META_EM = 6.6, CARD_EM = 7.2, CARD_META_EM = 6.2;  // mean character advances of the label fonts (px)

  // ---------------------------------------------------------------- small helpers
  function el(tag, cls, text) {
    var node = document.createElement(tag);
    if (cls) node.className = cls;
    if (text != null) node.textContent = text;
    return node;
  }
  function svg(tag, attrs) {
    var node = document.createElementNS(SVGNS, tag);
    if (attrs) for (var key in attrs) node.setAttribute(key, attrs[key]);
    return node;
  }
  function num(value) { return Number(value || 0).toLocaleString("en-US"); }
  function clamp(value, low, high) { return Math.max(low, Math.min(high, value)); }
  // A label for places that cannot typeset (map text): split by withMath's MARKUP tokens, code as typed and each
  // formula as tex-plain.js reduces it, never shown with its dollar signs.
  function plain(text) {
    text = String(text || "");
    var out = "", last = 0, match;
    MARKUP.lastIndex = 0;
    while ((match = MARKUP.exec(text))) {
      out += text.slice(last, match.index) + (match[1] !== undefined ? match[1] : match[2] !== undefined ? match[3].trim() :
        window.AutoformTexPlain.math(match[4] !== undefined ? match[4] : match[5]));
      last = MARKUP.lastIndex;
    }
    return out + text.slice(last);
  }
  var DONE = {fully_proved: 1, proved: 1, defined: 1, mathlib: 1};
  var PROGRESS = {can_prove: 1, stated: 1, can_state: 1, conditional: 1, statement_formalized: 1};
  // A project that tracks no Lean says so in its index: every result then looks alike, and the map shows no progress.
  function tracked() { return !model.index || model.index.tracks_lean !== false; }
  function group(status) { return !tracked() ? "planned" : DONE[status] ? "done" : PROGRESS[status] ? "progress" : "planned"; }
  var STATUS_WORDS = {fully_proved: "fully proved", proved: "proved", defined: "defined", mathlib: "in Mathlib",
    can_prove: "ready to prove", stated: "stated", can_state: "ready to state", conditional: "conditional",
    not_ready: "not ready", planned: "planned"};
  function statusWords(status) { return STATUS_WORDS[status] || String(status || "").replace(/_/g, " "); }
  // What a card says of its result: its status, or where the project tracks no Lean, its kind if it has one.
  function standing(row) { return tracked() ? statusWords(row.status) : row.caption || ""; }
  function mix(status) {
    var out = {done: 0, progress: 0, planned: 0};
    for (var key in status || {}) out[group(key)] += status[key];
    return out;
  }
  function progressText(summary) {
    return num(mix(summary.status).done) + " of " + num(summary.results) + " finished";
  }
  // The percentage the home page's "Fully proved" figure shows, as blueprint-dag.js has it: 0 and 100 only when exact,
  // and between them Python's round, which takes a half to the even neighbour.
  function percentage(done, total) {
    if (!total || !done) return 0;
    if (done === total) return 100;
    var exact = 100 * done / total, low = Math.floor(exact);
    return Math.max(1, Math.min(99, exact - low === 0.5 ? low + low % 2 : Math.round(exact)));
  }
  // How much of a part is fully proved, as the book says it of a topic, and of how many results; none where the project
  // tracks no Lean, the part holds no results, or its data does not count them.
  function share(summary) {
    var done = summary.fully_proved, total = summary.results;
    if (!tracked() || typeof done !== "number" || !(total > 0)) return null;
    return {text: percentage(done, total) + "% fully proved", of: num(done) + " of " + num(total) + (total === 1 ? " result" : " results")};
  }
  // A part's size in words, then its share fully proved, with the counts on hover.
  function sizeLine(summary, words) {
    var line = el("p", "", words), fully = share(summary);
    if (fully) { var said = el("span", "pm-share", fully.text + "."); said.title = fully.of + " fully proved"; line.append(" ", said); }
    return line;
  }
  // A closed part's tile is tinted by what most of it is.
  function tileKind(status) {
    var counts = mix(status), total = counts.done + counts.progress + counts.planned;
    if (!total) return "planned";
    return counts.done / total >= 0.9 ? "done" : (counts.done + counts.progress) / total >= 0.5 ? "progress" : "planned";
  }
  function color(kind) {
    return getComputedStyle(document.documentElement).getPropertyValue(kind === "done" ? "--pm-proved" : kind === "progress" ? "--pm-progress" : "--pm-planned").trim() || "#999";
  }
  function wrap(text, width, maxLines) {
    // Lines break at ordinary spaces only: a no-break space holds its neighbours together.
    var words = text.split(/[ \t\n]+/), lines = [], line = "";
    words.forEach(function (word) {
      if (!line) line = word;
      else if ((line + " " + word).length <= width) line += " " + word;
      else { lines.push(line); line = word; }
    });
    if (line) lines.push(line);
    if (lines.length > maxLines) { lines = lines.slice(0, maxLines); lines[maxLines - 1] = clip(lines[maxLines - 1] + "…", width); }
    return lines.map(function (l) { return clip(l, width); });
  }
  function clip(text, width) { return text.length > width ? text.slice(0, Math.max(1, width - 1)) + "…" : text; }

  // ---------------------------------------------------------------- data
  // One request per file (at most the index, search and 256 part files); a request that fails or times out is
  // forgotten, so the next use of the file asks again. In the book, the book's router reads the files
  // (blueprint-navigation.js fetchJSON) under its stall timeout and keeps no copy; the standalone page has no router
  // and fetches them itself, giving each request FETCH_MS in all.
  var cache = new Map(), FETCH_MS = 30000;
  function request(url, name, read) {
    var controller = window.AbortController ? new AbortController() : null;
    var timer = setTimeout(function () { if (controller) controller.abort(); }, FETCH_MS);
    return fetch(url, controller ? {signal: controller.signal} : undefined).then(function (response) {
      if (!response.ok) throw new Error("HTTP " + response.status + " for " + name);
      return read(response);
    }).then(function (data) { clearTimeout(timer); return data; }, function (error) {
      clearTimeout(timer);
      throw controller && controller.signal.aborted ? new Error("loading " + name + " timed out") : error;
    });
  }
  var routed = embedded && typeof book.autoformFetchJSON === "function" ? book.autoformFetchJSON : null;
  function fetchJSON(relative) {
    if (!cache.has(relative)) {
      var url = new URL(relative, mapBase);
      // The router's messages name no file, so the map adds it.
      cache.set(relative, (routed ? routed(url.href).catch(function (error) { throw new Error((error && error.message || error) + " for " + relative); })
        : request(url, relative, function (response) { return response.json(); }))
        .catch(function (error) { cache.delete(relative); throw error; }));
    }
    return cache.get(relative);
  }

  var model = {index: null, parts: new Map(), results: new Map(), search: null, searchLoading: null, graph: null, graphLoading: null};
  function part(id) { return model.parts.get(id); }
  function register(summary, parentId) {
    var known = model.parts.get(summary.id);
    if (known) { known.summary = summary; return known; }
    var record = {id: summary.id, summary: summary, parent: parentId, data: null, loading: null, box: null, ownBox: null, view: null, kids: [], results: []};
    model.parts.set(summary.id, record);
    var parent = model.parts.get(parentId);
    if (parent && parent.kids.indexOf(summary.id) < 0) parent.kids.push(summary.id);
    return record;
  }
  function chainOf(id) {
    var out = [];
    for (var at = part(id); at && at.id !== ROOT; at = part(at.parent)) out.unshift(at.id);
    return out;
  }
  function load(id) {
    var record = part(id);
    if (!record || record.id === ROOT) return Promise.resolve(record);
    if (record.data) return Promise.resolve(record);
    if (!record.loading) {
      // Parts share files: each holds the parts whose ids hash to it.
      record.retryAt = 0;
      record.loading = fetchJSON("parts/" + record.summary.file).then(function (shard) {
        var data = shard.parts && shard.parts[record.id];
        if (!data) throw new Error("Part " + record.id + " is missing from parts/" + record.summary.file);
        record.data = data;
        (data.children || []).forEach(function (child) { register(child, record.id); });
        (data.results || []).forEach(function (row) {
          model.results.set(row.id, {row: row, home: record.id, box: null});
          if (record.results.indexOf(row.id) < 0) record.results.push(row.id);
        });
        packChildren(record);
        if (record.parent === ROOT) outlineSoon();
        schedule();
        return record;
      }, function (error) {
        record.loading = null; record.retryAt = performance.now() + RETRY_MS;
        throw error;
      });
    }
    return record.loading;
  }

  // ---------------------------------------------------------------- layout (from the layout module)
  var stageSize = null;      // the stage the world was packed for
  function packRoot() {
    var root = part(ROOT), top = L.packLevels(model.index, stageSize);
    // For the browser tests: the shape the world was last packed for.
    host.dataset.pmPacked = stageSize.w >= stageSize.h ? "landscape" : "portrait";
    root.box = top.root;
    root.kids.forEach(function (id) { part(id).box = top.boxes[id] || null; });
    root.kids.forEach(function (id) { packChildren(part(id)); });
    // The opened part's opening, for the new packing.
    if (state.opened && part(state.opened) && part(state.opened).box) openedAt = opening(part(state.opened));
  }
  // A part's children and its own results, once both its box and its file are known.
  function packChildren(record) {
    if (record && record.data) linksFromOwn(record);
    if (!record || !record.box || !record.data) return;
    var boxes = L.packPart(record.data, record.box, stageSize);
    record.kids.forEach(function (id) { part(id).box = boxes[id] || null; });
    record.routes = boxes.$routes; record.routeZoom = boxes.$routeZoom;
    record.ownBox = boxes[record.id + "#results"] || null;
    var widths = record.kids.map(function (id) { return part(id).box ? part(id).box.w : 0; }).sort(function (a, b) { return a - b; });
    record.kidW = widths.length ? widths[widths.length >> 1] : null;
    var results = record.data.results || [];
    record.view = record.ownBox && results.length ?
      L.layoutCommunity(results, record.data.result_edges || [], record.data.boundary_edges || [], record.ownBox) : null;
    record.results.forEach(function (id) { var entry = model.results.get(id); if (entry) entry.box = record.view ? record.view.cards[id] || null : null; });
    ownPart(record);
    record.kids.forEach(function (id) { if (part(id).data) packChildren(part(id)); });
  }
  // As many neighbours as the server lists in each direction of a part's links (project_map.TOP_LINKS), and as many
  // results as it lists as a part's most used (project_map.TOP_EXPORTS).
  var LINKS_LISTED = 8, EXPORTS_LISTED = 8;
  // A part's own results beside its children are a part of their own on the map, "<part>#results", which a click picks
  // and opens as it does a part. The server files no link for them (a result straight in a part and one in a child of
  // it have that part as their common ancestor), so their links come from the part's boundary edges and the chain of
  // parts around each edge's other end. They sit one level below the part, beside its children, and name what the
  // server's links name for a part there: the other end's part at that depth, or its deepest part where that is
  // shallower, which, for a result straight in a part around this one, is that part's own results. So the rows depend
  // only on the part's file. They get their titles when the pane shows them (showPart, titleOwn), so loading a part
  // never reads search. The parts inside it that its results link with list it in turn (linksFromOwn). Its most-used
  // results count the edges into each from outside them, as the server counts a part's. The record stays out of the
  // part's kids, which the layout packs and the map draws as parts.
  function ownPart(record) {
    var id = record.id + "#results", own = part(id), data = record.data, results = data.results || [];
    if (!record.ownBox || !record.kids.length || !results.length) { if (own) own.box = null; return; }
    if (!own) {
      var mine = new Set(results.map(function (row) { return row.id; })), around = chainOf(record.id), depth = around.length;
      var chains = new Map((data.outside || []).map(function (row) { return [row[0], row[2]]; }));
      var named = {uses: new Map(), used_by: new Map()}, back = new Map(), parents = new Map(), titles = new Map();
      data.links.uses.concat(data.links.used_by).forEach(function (row) { titles.set(row[0], row[1]); });
      (data.boundary_edges || []).forEach(function (edge) {
        var userMine = mine.has(edge[0]), other = userMine ? edge[1] : edge[0], chain = chains.get(other);
        if (!chain || userMine === mine.has(edge[1])) return;
        var level = Math.min(depth, chain.length - 1), at = chain[level];
        if (around.indexOf(at) >= 0) at += "#results";
        else parents.set(at, level ? chain[level - 1] : null);
        var table = named[userMine ? "uses" : "used_by"];
        (table.get(at) || table.set(at, new Set()).get(at)).add(other);
        if (chain[depth - 1] === record.id) chain.slice(depth).forEach(function (holder) {
          var counts = back.get(holder) || back.set(holder, {uses: new Set(), usedBy: new Set()}).get(holder);
          counts[userMine ? "usedBy" : "uses"].add(userMine ? edge[0] : edge[1]);
        });
      });
      // Most results first, then the part's own reading order for its children, then ids: the map does not know where
      // a part outside reads.
      var rank = function (at) { var k = record.kids.indexOf(at); return k < 0 ? Infinity : k; };
      var rows = function (table) {
        return Array.from(table.keys()).map(function (at) { return [at, null, null, table.get(at).size]; })
          .sort(function (a, b) { return b[3] - a[3] || rank(a[0]) - rank(b[0]) || (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0); });
      };
      var uses = rows(named.uses), usedBy = rows(named.used_by), status = {}, exported = new Map();
      results.forEach(function (row) { status[String(row.status)] = (status[String(row.status)] || 0) + 1; });
      (data.boundary_edges || []).forEach(function (edge) {
        if (mine.has(edge[1]) && !mine.has(edge[0])) exported.set(edge[1], (exported.get(edge[1]) || 0) + 1);
      });
      // Most used first, then in the part's reading order.
      var api = results.filter(function (row) { return exported.has(row.id); })
        .map(function (row) { return [row.id, row.title, exported.get(row.id)]; })
        .sort(function (a, b) { return b[2] - a[2]; });
      own = {id: id, parent: record.id, loading: null, box: null, ownBox: null, view: null, kids: [], results: [], back: back,
        parents: parents, titles: titles,
        summary: {id: id, title: record.summary.title + " itself", results: results.length, status: status, parts: 0,
          api: api.slice(0, EXPORTS_LISTED), api_total: api.length, imports_total: 0, file: record.summary.file},
        data: {links: {uses: uses.slice(0, LINKS_LISTED), uses_total: uses.length,
          used_by: usedBy.slice(0, LINKS_LISTED), used_by_total: usedBy.length}}};
      model.parts.set(id, own);
      back.forEach(function (counts, holder) { if (part(holder) && part(holder).data) linksFromOwn(part(holder)); });
    }
    own.box = record.ownBox;
  }
  // An own part's rows get the titles of the parts they name, and of those parts' parents, from the parts the map has
  // loaded, the part's own links or search; while search loads, a row the map knows no title for shows its id.
  function titleOwn(own) {
    var missing = false;
    function titleOf(at) {
      var folder = /#results$/.test(at) && part(at.slice(0, -"#results".length));
      if (folder) return folder.summary.title + " itself";
      var row = model.search && model.search.partById.get(at);
      return part(at) ? part(at).summary.title : own.titles.has(at) ? own.titles.get(at) : row ? row[1] : null;
    }
    own.data.links.uses.concat(own.data.links.used_by).forEach(function (row) {
      var title = titleOf(row[0]), parent = own.parents.get(row[0]);
      row[1] = title === null ? row[0] : title;
      row[2] = parent ? titleOf(parent) : null;
      missing = missing || title === null || Boolean(parent) && row[2] === null;
    });
    if (missing && !model.search) {
      loadSearch().then(function () { titleOwn(own); if (shownPart === own.id) shownPart = null; schedule(); }, function () { /* ids stay */ });
    }
  }
  // A part inside another lists the other's own results among its links, once, where its results link with them. Their
  // title names the part they are in, so the row needs no parent's title.
  function linksFromOwn(record) {
    var links = record.data.links;
    if (!links || record.id === ROOT) return;
    chainOf(record.parent).forEach(function (around) {
      var own = part(around + "#results"), counts = own && own.back && own.back.get(record.id);
      if (!counts || (record.fromOwn || (record.fromOwn = new Set())).has(own.id)) return;
      record.fromOwn.add(own.id);
      [["uses", counts.uses], ["used_by", counts.usedBy]].forEach(function (pair) {
        if (pair[1].size) addLink(links, pair[0], [own.id, own.summary.title, null, pair[1].size]);
      });
    });
  }
  // A row joins a part's links by its count. Where the list is full, as the server cuts it, it joins only with more
  // links than the last listed, which then goes.
  function addLink(links, key, row) {
    var rows = links[key], total = links[key + "_total"] || rows.length, at = 0;
    var cut = total > rows.length || rows.length >= LINKS_LISTED;
    while (at < rows.length && rows[at][3] >= row[3]) at++;
    links[key + "_total"] = total + 1;
    if (cut && at >= rows.length) return;
    rows.splice(at, 0, row);
    if (cut) rows.pop();
  }

  // ---------------------------------------------------------------- page shell
  host.textContent = "";
  var app = el("div", "pm-app");
  var top = el("header", "pm-top");
  var home = el("a", "pm-home", "Home"); home.href = host.getAttribute("data-home") || "../";
  var trail = el("ol", "pm-trail"); trail.setAttribute("aria-label", "Where you are on the map");
  var searchBox = el("div", "pm-search");
  var search = el("input"); search.type = "search"; search.placeholder = "Search theorems by name or Lean name"; search.setAttribute("aria-label", "Search theorems by name or Lean name");
  search.setAttribute("autocomplete", "off");
  var hits = el("ul", "pm-hits"); hits.hidden = true; hits.id = "pm-hits"; hits.setAttribute("role", "listbox");
  search.setAttribute("aria-controls", "pm-hits");
  searchBox.append(search, hits);
  var tools = el("div", "pm-tools");
  var zoomOut = el("button", "", "−"), zoomIn = el("button", "", "+"), upLevel = el("button", "", "↑ Up"), fitAll = el("button", "", "Whole project");
  zoomOut.setAttribute("aria-label", "Zoom out"); zoomIn.setAttribute("aria-label", "Zoom in");
  upLevel.setAttribute("aria-label", "Up one level"); upLevel.title = "Up one level (Escape)";
  tools.append(zoomOut, zoomIn, upLevel, fitAll);
  top.append(home, trail, searchBox, tools);

  var side = el("aside", "pm-side"); side.setAttribute("aria-label", "Project outline");
  var sideInner = el("div", "pm-side-inner"); side.append(sideInner);
  var stage = el("main", "pm-stage");
  var canvas = svg("svg", {role: "application", "aria-label": "Map of the whole project. Drag, scroll or use the arrow keys to move; Control or Command with scroll, or plus and minus, to zoom."});
  canvas.setAttribute("tabindex", "0");
  var defs = svg("defs");
  // Markers do not inherit the colour of the line that uses them, so a highlighted route has its own, as does a faint
  // one.
  defs.innerHTML = ["pm-arrow", "pm-arrow-on", "pm-arrow-faint"].map(function (id) {
    return '<marker id="' + id + '" class="' + id + '" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto-start-reverse"><path d="M0,1 L10,5 L0,9 z"/></marker>';
  }).join("");
  // Labels draw last. A picked part's arrows to its neighbours cross other boxes, so they draw above everything but
  // the labels. A title over its box sits on a backdrop; backdrops have a layer of their own below every label, since
  // keep() appends a node only when it first creates it.
  var partLayer = svg("g"), miniLayer = svg("g"), resultLayer = svg("g"), cardRouteLayer = svg("g"), linkLayer = svg("g"),
    backdropLayer = svg("g"), labelLayer = svg("g");
  // As the stage moves between the map and a local graph, the frame it leaves fades out under the new one, and the
  // cards it carries across fly over both (carry, below).
  var ghostLayer = svg("g", {class: "pm-ghost", "aria-hidden": "true"}), flyLayer = svg("g", {class: "pm-flying", "aria-hidden": "true"});
  canvas.append(defs, ghostLayer, partLayer, miniLayer, resultLayer, cardRouteLayer, linkLayer, backdropLayer, labelLayer, flyLayer);
  // Titles with formulas, which SVG text cannot typeset. The layer is inert: each part's and card's own label already
  // names them, and MathJax would make every formula a tab stop.
  var mathLayer = el("div", "pm-tex-layer"); mathLayer.inert = true;
  // The formulas of a frame left behind fade out with the rest of it (carry, below).
  var mathGhost = el("div", "pm-tex-ghost"); mathGhost.inert = true;
  var pin = el("div", "pm-pin"); pin.hidden = true;
  var hint = el("div", "pm-hint", "");
  // A result's local graph names its focus and holds its level stepper, the hubs it shows as chips and the way back.
  var localPanel = el("div", "pm-local"); localPanel.hidden = true; localPanel.setAttribute("role", "group");
  stage.append(canvas, mathGhost, mathLayer, pin, hint, localPanel);
  var reader = el("aside", "pm-reader"); reader.setAttribute("aria-label", "Reading pane");
  var readerInner = el("div", "pm-reader-inner"); reader.append(readerInner);
  // Embedded, the book announces where the reader is.
  var live = el("p", "pm-sr"); if (!embedded) live.setAttribute("aria-live", "polite");
  app.append(top, side, stage, reader, live);
  if (embedded) {
    app.classList.add("pm-embedded");
    // The book's own drawing under the map listens on its stage: the map's pointer, wheel and keys stop at the map.
    ["pointerdown", "pointermove", "pointerup", "pointercancel", "wheel"].forEach(function (type) {
      host.addEventListener(type, function (event) { event.stopPropagation(); });
    });
    host.addEventListener("keydown", function (event) {
      if (!/^(Escape|Arrow|[-+=0]$)/.test(event.key)) return;
      event.stopPropagation();
      if (event.key === "Escape" && !event.defaultPrevented) { event.preventDefault(); escape(); }
    });
  }
  host.append(app);

  // ---------------------------------------------------------------- camera
  // The camera is the world point at the centre of the stage and the zoom k (screen px per world unit).
  var camera = {x: 0, y: 0, k: 1};
  var size = {w: 1, h: 1}, centre = null;
  // While the book's panes are dragged, what the map shows stays where it is on the page: whichever edge moves, and
  // whatever measures the stage first, the camera follows the stage's centre, up to the size the drag settles at.
  function measure() {
    var box = canvas.getBoundingClientRect();
    size.w = Math.max(1, box.width); size.h = Math.max(1, box.height);
    if (box.width <= 1 || box.height <= 1) return;
    var now = {x: box.left + box.width / 2, y: box.top + box.height / 2};
    if (centre && embedded && (settling || book.classList.contains("bp-dag-resizing"))) {
      camera = {x: camera.x + (now.x - centre.x) / camera.k, y: camera.y + (now.y - centre.y) / camera.k, k: camera.k};
    }
    centre = now;
  }
  function fitK(box, share) { return Math.min(size.w / box.w, size.h / box.h) * (share || 0.96); }
  function centerOf(box) { return [box.x + box.w / 2, box.y + box.h / 2]; }
  function toScreen(x, y) { return [(x - camera.x) * camera.k + size.w / 2, (y - camera.y) * camera.k + size.h / 2]; }
  function toWorld(sx, sy) { return [(sx - size.w / 2) / camera.k + camera.x, (sy - size.h / 2) / camera.k + camera.y]; }
  function screenBox(box) {
    var a = toScreen(box.x, box.y);
    return {x: a[0], y: a[1], w: box.w * camera.k, h: box.h * camera.k};
  }
  // The layout module's camera: the world point at the stage's top-left corner and the zoom.
  function cornerCamera() { return {x: camera.x - size.w / 2 / camera.k, y: camera.y - size.h / 2 / camera.k, z: camera.k}; }
  function limits() {
    var box = state.local ? state.local.layout.bounds : part(ROOT).box;
    return {low: Math.min(size.w / box.w, size.h / box.h) * 0.5, high: state.local ? 8 : 60000};
  }
  // framed: the part whose page the view shows as the map framed it, until a flight, the reader or a repack takes the
  // view elsewhere. A drag that turns the stage frames it again (repackInPlace). deselected: the statement the reader
  // let go of while the view showed its card, until a flight, a pick or the reader takes the view elsewhere; a turn
  // keeps it. dragPart: the part the view was in as a drag of the book's panes began with no flight under way, until a
  // flight or the reader takes the view elsewhere.
  var flight = null, framed = null, deselected = null, dragPart = null;
  function flyTo(target, done) {
    framed = deselected = dragPart = null; holdLoads = false;
    var range = limits();
    target = {x: target.x, y: target.y, k: clamp(target.k, range.low, range.high)};
    if (flight) { cancelAnimationFrame(flight.frame); flight = null; }
    // The current entry takes the flight's end at once, so Back and Forward straight after a jump keep each place.
    clearTimeout(cameraTimer);
    try { if (history.state && history.state.pm) history.replaceState(Object.assign({}, history.state, {camera: target}), ""); } catch (_e) { /* ignore */ }
    // Drawn at once, so `done` sees the parts at the target, as at a flight's last frame. Nothing flies to where a drag of
    // the book's panes sent the map either (land, below), nor to the book's first view of its page (painted, above).
    var sent = landing || navEpoch === landingEpoch;
    if (sent) landingEpoch = -1;
    if (reduceMotion || sent || unpainted) { camera = target; render(); rememberCamera(); if (done) done(); painted(); return; }
    var start = {x: camera.x, y: camera.y, k: camera.k}, began = performance.now(), duration = 560;
    flight = {frame: 0, target: target};
    var step = function (now) {
      var t = Math.min(1, (now - began) / duration), e = t < 0.5 ? 2 * t * t : 1 - Math.pow(-2 * t + 2, 2) / 2;
      // Interpolate the scale geometrically, so a deep zoom does not rush its last screens.
      camera = {x: start.x + (target.x - start.x) * e, y: start.y + (target.y - start.y) * e,
        k: Math.exp(Math.log(start.k) + (Math.log(target.k) - Math.log(start.k)) * e)};
      render();
      if (t < 1) flight.frame = requestAnimationFrame(step); else { flight = null; rememberCamera(); if (done) done(); }
    };
    flight.frame = requestAnimationFrame(step);
  }
  // Opening a part fits its content, not its whole box, or comes closer when most of its children would be too small
  // to label (the layout module decides); the layout module's camera holds the stage's top-left corner, and keeps a
  // card of the part's own results whole on the stage.
  function contentCamera(record) {
    var children = {}, cards = [];
    record.kids.forEach(function (id) { var child = part(id); if (child && child.box) children[id] = child.box; });
    if (record.view) record.results.forEach(function (id) { if (record.view.cards[id]) cards.push(record.view.cards[id]); });
    var corner = L.focusCamera(record.box, children, size, cards);
    return {x: corner.x + size.w / 2 / corner.z, y: corner.y + size.h / 2 / corner.z, k: corner.z};
  }
  function flyToContent(record, done) { flyTo(contentCamera(record), done); framed = record.id; }
  function zoomAt(factor, sx, sy) {
    var range = limits(), k = clamp(camera.k * factor, range.low, range.high);
    var world = factor > 1 ? towardContent(toWorld(sx, sy)) : toWorld(sx, sy);
    camera = {x: world[0] - (sx - size.w / 2) / k, y: world[1] - (sy - size.h / 2) / k, k: k};
    schedule();
  }
  // Zooming in over a gap or a title heads for what is inside, so a drill lands on content, not between parts: the
  // point that stays under the pointer moves just inside the nearest child or card of the deepest part around it.
  function towardContent(at) {
    var record = part(ROOT);
    if (state.local || !record.box || !inBox(record.box, at)) return at;
    for (;;) {
      var targets = [];
      record.kids.forEach(function (id) { if (part(id).box) targets.push({box: part(id).box, part: part(id)}); });
      record.results.forEach(function (id) { var entry = model.results.get(id); if (entry && entry.box) targets.push({box: entry.box}); });
      if (!targets.length) return at;
      var hit = targets.find(function (target) { return inBox(target.box, at); });
      if (hit && !hit.part) return at;
      if (hit) { record = hit.part; continue; }
      var near = targets.reduce(function (best, target) { return distance(target.box, at) < distance(best.box, at) ? target : best; });
      var b = near.box, ix = Math.min(12 / camera.k, b.w / 2), iy = Math.min(12 / camera.k, b.h / 2);
      return [clamp(at[0], b.x + ix, b.x + b.w - ix), clamp(at[1], b.y + iy, b.y + b.h - iy)];
    }
  }
  function inBox(b, at) { return at[0] >= b.x && at[0] <= b.x + b.w && at[1] >= b.y && at[1] <= b.y + b.h; }
  function distance(b, at) { return Math.hypot(Math.max(b.x - at[0], 0, at[0] - b.x - b.w), Math.max(b.y - at[1], 0, at[1] - b.y - b.h)); }
  function fitProject(instant) {
    var box = part(ROOT).box, k = Math.min(size.w / box.w, size.h / box.h), target = {x: box.x + box.w / 2, y: box.y + box.h / 2, k: k};
    // A world packed taller than its stage (many regions on a narrow screen) opens at full width, top-aligned, and pans
    // down. One packed for a stage of another shape, as after a pane drag, fits whole.
    if (box.h > stageSize.h && box.h / box.w > size.h / size.w * 1.05) { k = size.w / box.w; target = {x: box.x + box.w / 2, y: box.y + size.h / 2 / k, k: k}; }
    // An instant fit replaces a flight under way, whose end was worked out for the stage as it was.
    if (instant) { if (flight) { cancelAnimationFrame(flight.frame); flight = null; } camera = target; schedule(); }
    else flyTo(target);
  }

  // ---------------------------------------------------------------- state
  // focusPart pins the reading pane and trail to a part the reader asked for (ROOT for the whole project) until they
  // move the map themselves; then both follow the part that fills the view.
  // picked: a part chosen with one click, shown where it is with its neighbours (a second click goes inside).
  // opened: the part a second click went inside, whose arrows show whenever the view is in it (viewPart), until the next
  // navigation other than the book showing it again; closing a local graph opened from it brings it back.
  // links: the shown part's neighbours by role (uses, used-by, both); linkHover: the neighbour under the pointer in the panel.
  // local: the result whose local graph replaces the map on the stage, with its level, view and layout, and the map's
  // camera and selection from before it opened, which Escape restores.
  var state = {selected: null, related: null, focusPart: null, facets: null, picked: null, opened: null, links: null, linkHover: null, error: null, local: null};
  var pending = false;
  function schedule() {
    if (pending) return;
    pending = true;
    requestAnimationFrame(function () { pending = false; render(); });
  }
  function release() { framed = deselected = dragPart = null; if (state.focusPart && !state.selected) state.focusPart = null; }

  // ---------------------------------------------------------------- render
  var keyed = new Map(), used = new Set();
  // Each key always gets the same attributes, so a node reused across frames never keeps a stale one.
  function keep(layer, key, tag, attrs) {
    var node = keyed.get(key);
    if (!node) { node = svg(tag); node.dataset.key = key; keyed.set(key, node); }
    if (node.parentNode !== layer) layer.appendChild(node);
    for (var name in attrs) if (node.getAttribute(name) !== String(attrs[name])) node.setAttribute(name, attrs[name]);
    used.add(key);
    return node;
  }
  function setText(node, text) { if (node.textContent !== text) node.textContent = text; return node; }
  // A title with a formula is HTML over the canvas, set by the site's MathJax; other titles stay SVG text. Its node
  // outlives the frames it is off screen, so a typeset title comes back without typesetting again.
  var mathNodes = new Map(), mathUsed = new Set(), mathPending = false;
  function hasMath(text) {
    if (!window.AutoformMath) return false;
    // A formula as withMath reads one: a lone dollar sign keeps the title SVG text.
    MARKUP.lastIndex = 0;
    for (var match; (match = MARKUP.exec(text));) if (match[4] !== undefined || match[5] !== undefined) return true;
    return false;
  }
  // New formulas wait hidden while MathJax sets them, until every pass started on the node has settled; one MathJax
  // could not set then shows as typed, as in the book.
  function typesetHidden(node) {
    node.texPasses = (node.texPasses || 0) + 1;
    node.classList.add("pm-tex-waiting");
    var settled = function () { if (!--node.texPasses) node.classList.remove("pm-tex-waiting"); };
    typeset(node).then(settled, settled);
  }
  function mathTitle(key, text, cls, x, baseline, width, size, step, lines) {
    var node = mathNodes.get(key);
    if (!node) { node = withMath(el("div"), text); mathNodes.set(key, node); }
    // The first line's baseline lands where the SVG text's would: half a line down, plus about a third of the font size.
    var style = "left:" + Math.round(x) + "px;top:" + Math.round(baseline - step / 2 - size * 0.35) + "px;width:" + Math.max(0, Math.round(width)) +
      "px;font-size:" + size + "px;line-height:" + step + "px;-webkit-line-clamp:" + lines;
    if (node.className !== "pm-tex " + cls) node.className = "pm-tex " + cls;
    if (node.getAttribute("style") !== style) node.setAttribute("style", style);
    if (node.parentNode !== mathLayer) { mathLayer.appendChild(node); if (!node.querySelector("mjx-container")) mathPending = true; }
    mathUsed.add(key);
  }
  // Deep zooms put ancestors' edges tens of millions of pixels away, where the compositor's float32 loses whole pixels;
  // geometry is cut to a margin around the stage first. Clamping each coordinate keeps an orthogonal route's visible
  // part exactly and folds the rest onto the margin, out of sight.
  var MARGIN = 2000;
  function cx(x) { return clamp(x, -MARGIN, size.w + MARGIN); }
  function cy(y) { return clamp(y, -MARGIN, size.h + MARGIN); }
  function placeRect(rect, b) {
    var x = cx(b.x), y = cy(b.y);
    rect.setAttribute("x", x); rect.setAttribute("y", y);
    rect.setAttribute("width", Math.max(1, cx(b.x + b.w) - x)); rect.setAttribute("height", Math.max(1, cy(b.y + b.h) - y));
  }
  function onScreen(b) { return b.x + b.w > -40 && b.x < size.w + 40 && b.y + b.h > -40 && b.y < size.h + 40; }
  // A part with parts inside stays one named tile until most of them could carry a name of their own, so the map
  // reveals the next level at the scale where it can be read, not wherever a parent happens to be large.
  function isOpen(record, b) {
    return record.id === ROOT || (!!record.data && b.w >= OPEN_W && b.h >= OPEN_H && (!record.kidW || record.kidW * camera.k >= KID_LABEL_W));
  }
  // The part the view is in: the deepest open part under the centre that fills most of the stage.
  function covers(b) {
    return b.x <= size.w / 2 && b.x + b.w >= size.w / 2 && b.y <= size.h / 2 && b.y + b.h >= size.h / 2 &&
      Math.min(b.w, size.w) * Math.min(b.h, size.h) >= size.w * size.h * 0.45;
  }
  // The part opened with a second click is the part the view is in instead, over every part but those inside it, while
  // it shows over 45% of the share of the stage its opening showed it over and lies no further from the stage's centre
  // than its opening left it, give or take 40 px, however the opening framed it: a wide, short part opens over less than
  // half the stage, and one with many small parts inside opens closer, at the stage's top left. A part inside it takes
  // the view only once it fills the view with the camera closer than the opening. openedAt: the opened part's opening,
  // taken as it opened (flyToPart) or the world was packed again (packRoot), and kept with a local graph opened from
  // it: its zoom, the share of the stage it showed the part over, and how far the part lay from the centre.
  var openedAt = null;
  function inSight(b) { return Math.max(0, Math.min(b.x + b.w, size.w) - Math.max(b.x, 0)) * Math.max(0, Math.min(b.y + b.h, size.h) - Math.max(b.y, 0)); }
  function offCentre(b) { return Math.hypot(Math.max(b.x - size.w / 2, 0, size.w / 2 - b.x - b.w), Math.max(b.y - size.h / 2, 0, size.h / 2 - b.y - b.h)); }
  // Whether the opened part, with its box b on the screen, keeps the view.
  function holds(b, start) { return covers(b) || inSight(b) >= 0.45 * start.seen * size.w * size.h && offCentre(b) <= start.off + 40; }
  function opening(record) {
    var range = limits(), at = contentCamera(record), k = clamp(at.k, range.low, range.high), b = record.box;
    var shown = {x: (b.x - at.x) * k + size.w / 2, y: (b.y - at.y) * k + size.h / 2, w: b.w * k, h: b.h * k};
    return {id: record.id, k: k, seen: inSight(shown) / (size.w * size.h), off: offCentre(shown)};
  }
  var deepestAtCenter = null;
  // The part the view is in: the pinned title and the empty-stage hint follow it. The panel and trail follow a picked part.
  function viewPart() { return state.focusPart ? part(state.focusPart) || part(ROOT) : deepestAtCenter; }
  function currentPart() { return state.picked && part(state.picked) ? part(state.picked) : viewPart(); }
  function render() {
    // A world packed for no stage, as when the book hid the map from the start, is not drawn.
    if (!part(ROOT) || !part(ROOT).box || stageSize.w <= 1) return;
    measure();
    used = new Set(); mathUsed = new Set();
    if (state.local) { drawLocal(); sweep(); return; }
    deepestAtCenter = part(ROOT);
    var onPath = state.selected && model.results.get(state.selected) ? new Set(chainOf(model.results.get(state.selected).home)) : null;
    var labelBoxes = {}, closed = {}, communities = [], layered = [], drawn = new Set(), tiles = [];
    // start: the opened part's opening (above); keeps: whether the opened part keeps the view; inside: whether the part
    // visited lies inside it.
    var start = openedAt && openedAt.id === state.opened ? openedAt : null, keeps = false;
    (function visit(record, inside) {
      if (!record.box) return;
      var b = screenBox(record.box);
      // A part off the stage is not drawn, but its box still keeps arrows between neighbours out (bow).
      if (record.id !== ROOT && !onScreen(b)) { tiles.push(b); return; }
      if (record.id !== ROOT && !holdLoads && !record.data && b.w >= OPEN_W && b.h >= OPEN_H && !(record.retryAt > performance.now())) load(record.id).catch(report);
      var open = isOpen(record, b), opened = Boolean(start) && record.id === start.id;
      if (record.id !== ROOT) {
        if (opened) keeps = holds(b, start);
        else if (open && covers(b) && (!inside || camera.k > start.k * 1.01)) deepestAtCenter = record;
        drawPart(record, b, open, onPath);
        drawn.add(record.id); tiles.push(b);
        if (b.w >= LABEL_MIN_W) labelBoxes[record.id] = record.box;
        if (!open) closed[record.id] = true;
      }
      if (!open) return;
      if (record.routes && record.routes.length) layered.push(record);
      record.kids.forEach(function (id) { visit(part(id), inside || opened); });
      var ownTile = drawOwnBox(record);
      if (ownTile) tiles.push(ownTile);
      // A part's own results opened ("<part>#results") keep the view by their own box, which visit passes by.
      if (ownTile && start && start.id === record.id + "#results") keeps = holds(ownTile, start);
      if (record.view) communities.push(record);
      // Beside other children, a part's own results have a band of their own to name them.
      if (record.ownBox && record.ownBox.band && record.kids.length && screenBox(record.ownBox).w >= LABEL_MIN_W) labelBoxes[record.id + "#results"] = record.ownBox;
    })(part(ROOT), false);
    // Once every part is visited, so no part outside the opened one takes the view from it for coming later.
    if (keeps && chainOf(deepestAtCenter.id).indexOf(start.id) < 0) deepestAtCenter = part(start.id);
    // Titles keep below the pinned title, in the room the layout module leaves for it.
    var pinnedPart = pinned(), slots = L.placeLabels(labelBoxes, cornerCamera(),
      pinnedPart ? {w: size.w, h: size.h, top: L.constants.TITLE_ROOM, pinned: pinnedPart.id} : size, closed);
    var arrowed = drawLinks(tiles);
    layered.forEach(function (record) { drawPartRoutes(record, arrowed); });
    communities.forEach(function (record) { if (drawCommunity(record)) drawn.add(record.id + "#results"); });
    drawLabels(slots);
    drawPin(pinnedPart);
    explainEmpty(drawn);
    sweep();
    if (!state.selected) showPart(currentPart());
  }
  // What the frame did not draw goes, new formulas are set, and the trail follows. The first frame of a transition
  // keeps what it does not draw a moment, in its layers' order and out of the tab order, to fade out under it.
  function sweep() {
    if (pull && pull.collect) layers.forEach(function (layer) {
      Array.prototype.slice.call(layer.childNodes).forEach(function (node) {
        var key = node.dataset && node.dataset.key;
        if (!key || used.has(key) || keyed.get(key) !== node) return;
        keyed.delete(key); node.removeAttribute("tabindex");
        pull.ghosts.set(key, ghostLayer.appendChild(node));
      });
    });
    keyed.forEach(function (node, key) { if (!used.has(key)) { node.remove(); keyed.delete(key); } });
    mathNodes.forEach(function (node, key) {
      if (mathUsed.has(key) || node.parentNode === mathGhost) return;
      if (pull && pull.collect && node.parentNode === mathLayer) mathGhost.appendChild(node); else node.remove();
    });
    if (mathPending) { mathPending = false; typesetHidden(mathLayer); }
    updateTrail();
  }
  function drawPart(record, b, open, onPath) {
    // A part as wide as the stage fills the view across: an outline on it would read as a rule across the stage.
    var dim = state.related && !state.related.parts.has(record.id), wide = b.x <= 0 && b.x + b.w >= size.w;
    var fully = share(record.summary);
    var holder = keep(partLayer, "part:" + record.id, "g", {
      class: "pm-part " + (open ? "pm-open" : "pm-tile pm-tile-" + tileKind(record.summary.status)) + (dim ? " pm-dimmed" : "") +
        (state.focusPart === record.id ? " pm-focus" : "") + (onPath && onPath.has(record.id) ? " pm-on-path" : "") +
        (!state.selected && state.links && state.links.has(record.id) ? " pm-" + state.links.get(record.id) : "") +
        (state.linkHover === record.id ? " pm-link-hover" : "") + (state.picked === record.id ? " pm-picked" : "") +
        (wide ? " pm-stage-wide" : ""),
      tabindex: open ? -1 : 0, role: "button", "data-part": record.id,
      "aria-label": plain(record.summary.title) + ", " + num(record.summary.results) + " results" + (fully ? ", " + fully.text : "") +
        (record.summary.api_total ? ", " + num(record.summary.api_total) + " used elsewhere" : "")});
    var shape = holder.firstChild || holder.appendChild(svg("rect"));
    placeRect(shape, b);
    shape.setAttribute("rx", corner(b));
    // Its hover text gives its share and the counts, as the reading pane does, which the book's map does not show.
    if (!holder.querySelector("title")) {
      holder.appendChild(svg("title")).textContent = plain(record.summary.title) + (fully ? " · " + fully.text + " (" + fully.of + ")" : "");
    }
    // Closed, a part shows its parts faintly, sized by their results and tinted by their status, where they will sit
    // once it opens; the names come then.
    if (!open && b.w >= 120 && b.h >= 80) record.kids.forEach(function (id) {
      var kid = part(id);
      if (!kid.box) return;
      var mini = keep(miniLayer, "mini:" + id, "rect", {class: "pm-mini pm-mini-" + tileKind(kid.summary.status), rx: 2});
      placeRect(mini, screenBox(kid.box));
    });
  }
  // An open part's own results beside its children, as a part of their own (ownPart): a box under their cards, which a
  // click beside the cards picks. Transparent, it is outlined only while hovered, focused, picked, the view's part, or
  // a neighbour of the part shown (project-map.css). Returns its box on the screen, drawn or off the stage, which keeps
  // arrows between neighbours out as a part's tile does (bow).
  function drawOwnBox(record) {
    var own = part(record.id + "#results");
    if (!own || !own.box) return null;
    var b = screenBox(own.box);
    if (!onScreen(b)) return b;
    // As wide as the stage, its outline would read as a rule across it, as on a part (drawPart).
    var wide = b.x <= 0 && b.x + b.w >= size.w;
    var holder = keep(partLayer, "part:" + own.id, "g", {
      class: "pm-part pm-own" + (state.focusPart === own.id ? " pm-focus" : "") +
        (!state.selected && state.links && state.links.has(own.id) ? " pm-" + state.links.get(own.id) : "") +
        (state.linkHover === own.id ? " pm-link-hover" : "") + (state.picked === own.id ? " pm-picked" : "") +
        (wide ? " pm-stage-wide" : ""),
      tabindex: 0, role: "button", "data-part": own.id, "aria-label": plain(own.summary.title) + ", " + num(own.summary.results) + " results"});
    var shape = holder.firstChild || holder.appendChild(svg("rect"));
    placeRect(shape, b);
    shape.setAttribute("rx", corner(b));
    if (!holder.querySelector("title")) holder.appendChild(svg("title")).textContent = plain(own.summary.title);
    return b;
  }
  // An orthogonal route as a screen path, its corners rounded to radius.
  function routePath(points, radius) {
    var pts = [];
    for (var i = 0; i < points.length; i += 2) { var at = toScreen(points[i], points[i + 1]); pts.push([cx(at[0]), cy(at[1])]); }
    // Corners stay tight when the camera is far closer than the route's own level.
    var r = Math.min(radius * camera.k, 14), d = "M" + pts[0][0].toFixed(1) + "," + pts[0][1].toFixed(1);
    for (i = 1; i < pts.length - 1; i++) {
      var p0 = pts[i - 1], p1 = pts[i], p2 = pts[i + 1];
      var l1 = Math.hypot(p1[0] - p0[0], p1[1] - p0[1]), l2 = Math.hypot(p2[0] - p1[0], p2[1] - p1[1]);
      // A leg that clamping folded to nothing keeps its corner, so the path never cuts a diagonal.
      if (!l1 || !l2) { d += "L" + p1[0].toFixed(1) + "," + p1[1].toFixed(1); continue; }
      var rr = Math.min(r, l1 / 2, l2 / 2);
      d += "L" + (p1[0] - (p1[0] - p0[0]) / l1 * rr).toFixed(1) + "," + (p1[1] - (p1[1] - p0[1]) / l1 * rr).toFixed(1) +
        "Q" + p1[0].toFixed(1) + "," + p1[1].toFixed(1) + " " +
        (p1[0] + (p2[0] - p1[0]) / l2 * rr).toFixed(1) + "," + (p1[1] + (p2[1] - p1[1]) / l2 * rr).toFixed(1);
    }
    var last = pts[pts.length - 1];
    return d + "L" + last[0].toFixed(1) + "," + last[1].toFixed(1);
  }
  function routeVisible(points) {
    var x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    for (var i = 0; i < points.length; i += 2) { x0 = Math.min(x0, points[i]); x1 = Math.max(x1, points[i]); y0 = Math.min(y0, points[i + 1]); y1 = Math.max(y1, points[i + 1]); }
    var a = toScreen(x0, y0), b = toScreen(x1, y1);
    return onScreen({x: a[0], y: a[1], w: b[0] - a[0], h: b[1] - a[1]});
  }
  function arrow(on) { return on ? "url(#pm-arrow-on)" : "url(#pm-arrow)"; }
  function linkWords(route, titleOf) {
    var main = route.weights[0] + route.weights[1], back = route.weights[2] + route.weights[3];
    return titleOf(route.to) + " uses " + titleOf(route.from) + ": " + num(main) + (main === 1 ? " link" : " links") +
      (route.both ? "; " + titleOf(route.from) + " uses " + titleOf(route.to) + ": " + num(back) + (back === 1 ? " link" : " links") : "");
  }
  // The arrows of the picked part, or of the part a second click opened, to the parts its reading pane lists, beside
  // the few links drawn at rest (drawPartRoutes): straight to each neighbour the map has a box for, in from what it
  // builds on, out to what uses it, thicker for more results. Dots flow along each from what is used to what uses it.
  // A pair linked both ways gets two arrows, kept apart. A part inside a closed tile shows only as that tile, on the
  // stage or off it, so its arrows end there: the arrows that end on one tile become one, and one whose ends both fall
  // in one tile is not drawn. Its count is a floor when the pane lists only some of that side's parts, unless the tile
  // is the one part a row names and that row counts all of it: a row names a part at the picked part's depth, counting
  // everything inside it, or, when the other part is shallower, that part's own results. The arrows of the part the
  // view is in, as an opened part is, show on the stage (armsBox). Tiles are the boxes of the parts this frame drew or
  // left off the stage, which an arrow between neighbours keeps out of (bow). Returns the arrows drawn, as "uses:" or
  // "used-by:" and the tile's id.
  function drawLinks(tiles) {
    var opened = state.opened && viewPart() === part(state.opened) ? state.opened : null;
    var record = state.selected ? null : part(state.picked || opened), links = record && record.data && record.data.links;
    if (!links || !record.box) return new Set();
    function shownAs(id) {
      return part(chainOf(id).filter(function (p) { return !isOpen(part(p), screenBox(part(p).box)); })[0] || id);
    }
    var home = shownAs(record.id), here = armsBox(screenBox(home.box), home === viewPart()), ends = new Map(), most = 1;
    [["uses", links.uses], ["used-by", links.used_by]].forEach(function (pair) {
      pair[1].forEach(function (row) {
        var tile = part(row[0]) && part(row[0]).box ? shownAs(row[0]) : null;
        if (!tile || tile === home) return;
        var key = pair[0] + ":" + tile.id, end = ends.get(key) || {role: pair[0], tile: tile, count: 0, ids: []};
        end.count += row[3]; end.ids.push(row[0]); ends.set(key, end); most = Math.max(most, end.count);
      });
    });
    ends.forEach(function (end, key) {
      var there = screenBox(end.tile.box), pair = end.role === "uses" ? [there, here] : [here, there];
      var away = there.x > size.w || there.y > size.h || there.x + there.w < 0 || there.y + there.h < 0;
      var both = ends.has((end.role === "uses" ? "used-by:" : "uses:") + end.tile.id);
      var d = bow(pair[0], pair[1], both, tiles), width = (1.5 + 3 * Math.sqrt(end.count / most)).toFixed(2);
      var path = keep(linkLayer, "link:" + key, "path", {
        d: d, class: "pm-link" + (end.ids.indexOf(state.linkHover) >= 0 ? " pm-link-hover" : "") + (away ? " pm-link-away" : ""),
        "stroke-width": width, "marker-end": arrow(true)});
      keep(linkLayer, "flow:" + key, "path", {d: d, class: "pm-link pm-flowing" + (away ? " pm-link-away" : ""), "stroke-width": width});
      var title = plain(record.summary.title), name = plain(end.tile.summary.title);
      var some = end.role === "uses" ? links.uses.length < links.uses_total : links.used_by.length < links.used_by_total;
      var whole = end.ids.join() === end.tile.id && (chainOf(end.tile.id).length === chainOf(record.id).length || !end.tile.summary.parts);
      var count = (some && !whole ? "at least " : "") + num(end.count) + (end.count === 1 ? " result" : " results");
      setText(path.firstChild || path.appendChild(svg("title")),
        end.role === "uses" ? title + " uses " + count + " in " + name : count + " in " + name + (end.count === 1 ? " uses " : " use ") + title);
    });
    return new Set(ends.keys());
  }
  // The box a picked or opened part's arrows leave from. The part the view is in can fill the stage, with its neighbours
  // off it, so a side keeps 40 px inside the stage, and the top and the foot 84 px, clear of the title that pins at the
  // top as the part scrolls off and of the hint and the book's zoom tools: each arrow shows on its neighbour's side.
  // Another part keeps its sides on the stage, so its ends stay on its edges while it shows whole, and draws a side off
  // the stage as far inside as it lies outside, up to those margins and the middle of what shows, so its ends move on as
  // the camera does. An axis too short for both margins keeps its own sides.
  function armsBox(b, inView) {
    var low = [40, 84], high = [size.w - 40, size.h - 84], from = [b.x, b.y], to = [b.x + b.w, b.y + b.h];
    for (var i = 0; i < 2; i++) {
      var stage = i ? size.h : size.w, mid = (Math.max(from[i], 0) + Math.min(to[i], stage)) / 2;
      if (high[i] - low[i] < 1) continue;
      var a = inView ? Math.max(from[i], low[i]) : from[i] < 0 ? Math.min(-from[i], low[i], mid) : from[i];
      var z = inView ? Math.min(to[i], high[i]) : to[i] > stage ? Math.max(2 * stage - to[i], high[i], mid) : to[i];
      if (z - a >= 1) { from[i] = a; to[i] = z; }
    }
    return {x: from[0], y: from[1], w: to[0] - from[0], h: to[1] - from[1]};
  }
  // Where the segment from p to q lies within MARGIN of the stage, the room the map draws in, as [t0, t1] along it; null
  // when it misses that room.
  function inRoom(p, q) {
    var t0 = 0, t1 = 1;
    for (var i = 0; i < 2; i++) {
      var d = q[i] - p[i], lo = -MARGIN, hi = (i ? size.h : size.w) + MARGIN;
      if (!d) { if (p[i] < lo || p[i] > hi) return null; continue; }
      var a = (lo - p[i]) / d, b = (hi - p[i]) / d;
      t0 = Math.max(t0, Math.min(a, b)); t1 = Math.min(t1, Math.max(a, b));
    }
    return t0 <= t1 ? [t0, t1] : null;
  }
  // How far a point lies inside the room the map draws in, MARGIN around the stage; below 0 outside it.
  function depth(point) { return Math.min(point[0] + MARGIN, size.w + MARGIN - point[0], point[1] + MARGIN, size.h + MARGIN - point[1]); }
  // A point on a box's edge moved along it so that a line through it, square to `left`, moves `by` px toward `left`:
  // at most ten times that along the edge, and clear of the corners drawPart rounds.
  function slide(box, point, left, by) {
    var i = Math.abs(point[0] - box.x) < 1e-6 || Math.abs(point[0] - box.x - box.w) < 1e-6 ? 1 : 0, moved = point.slice();
    var lo = (i ? box.y : box.x) + corner(box), hi = (i ? box.y + box.h : box.x + box.w) - corner(box);
    var along = by * Math.min(10, 1 / Math.max(Math.abs(left[i]), 1e-9)) * (left[i] < 0 ? -1 : 1);
    moved[i] = clamp(point[i] + along, Math.min(lo, hi), Math.max(lo, hi));
    return moved;
  }
  // A gentle curve from one box's edge to the other's, bowed to its left, so a reverse arrow bows the other way. Its
  // ends lie where the line between the boxes' middles leaves them, moved clear of the corners drawPart rounds. Boxes
  // less than 60 px apart with a clear gap between two of their sides get an arrow along that gap instead (gapRun). As
  // an end nears the edge of the room the map draws in, within half its margin, the bow fades and both ends slide along
  // their edges until the line lies 3 px to its left; past that edge the arrow runs straight along the true bearing,
  // cut there. So a pair linked both ways shows two lines 6 px apart, closer only where an end cannot slide into a
  // rounded corner or off a short edge, and no arrow jumps as a part crosses that edge.
  function bow(a, b, both, others) {
    var p = edgeToward(a, [b.x + b.w / 2, b.y + b.h / 2]), q = edgeToward(b, [a.x + a.w / 2, a.y + a.h / 2]);
    var dx = q[0] - p[0], dy = q[1] - p[1], length = Math.hypot(dx, dy) || 1, left = [dy / length, -dx / length];
    var apart = Math.hypot(Math.max(a.x - b.x - b.w, 0, b.x - a.x - a.w), Math.max(a.y - b.y - b.h, 0, b.y - a.y - a.h));
    var run = apart < 60 ? gapRun(a, b, left, both, others || []) : null, m;
    if (run) {
      p = run[0]; m = run[1]; q = run[2];
    } else {
      p = alongEdge(a, p, left); q = alongEdge(b, q, left);
      var fade = clamp(Math.min(depth(p), depth(q)) / (MARGIN / 2), 0, 1);
      if (fade < 1) {
        p = slide(a, p, left, 3 * (1 - fade)); q = slide(b, q, left, 3 * (1 - fade));
        var room = inRoom(p, q);
        if (room && (room[0] > 0 || room[1] < 1)) {
          var from = [0, 1].map(function (i) { return p[i] + (q[i] - p[i]) * room[0]; });
          var to = [0, 1].map(function (i) { return p[i] + (q[i] - p[i]) * room[1]; });
          return "M" + cx(from[0]).toFixed(1) + "," + cy(from[1]).toFixed(1) + " Q" + cx((from[0] + to[0]) / 2).toFixed(1) + "," +
            cy((from[1] + to[1]) / 2).toFixed(1) + " " + cx(to[0]).toFixed(1) + "," + cy(to[1]).toFixed(1);
        }
      }
      var bend = Math.min(90, length * 0.18) * fade;
      m = [(p[0] + q[0]) / 2 + dy / length * bend, (p[1] + q[1]) / 2 - dx / length * bend];
    }
    return "M" + cx(p[0]).toFixed(1) + "," + cy(p[1]).toFixed(1) + " Q" + cx(m[0]).toFixed(1) + "," + cy(m[1]).toFixed(1) +
      " " + cx(q[0]).toFixed(1) + "," + cy(q[1]).toFixed(1);
  }
  // An arrow along the gap between a side of a and the side of b across it, as [tail, bend, head]: its ends lie on
  // those sides, clear of their rounded corners, up to 4 + 0.6 x (60 - the gap) px apart along it, its head toward
  // b's middle, or to the arrow's left when the middles line up. It bends halfway across the gap to land square on b.
  // A lone arrow centres, as far as the sides allow, on where they face each other, or on the gaps' crossing when the
  // boxes meet only at a corner. A pair linked both ways shares a point there, and each arrow leaves it for its own
  // side as far as that side has room, so the two never cross; their ends keep 8 px apart where the sides have room.
  // Where the sides face each other, an end keeps off any stretch of its side that faces, across the gap, a third part
  // level with the other side, unless that leaves an arrow under 24 px long. With a gap along both axes, as at a
  // corner, the arrow crosses the wider one it can, the one across x on a tie; null when another part lies in the way
  // across both. Ties count to within rounding, so the choices hold while the camera moves.
  function gapRun(a, b, left, both, others) {
    var best = null, widest = -Infinity;
    function edge(low, high, r) { return [Math.min(low + r, high - r), Math.max(low + r, high - r)]; }
    // The offsets from s, times sign, at which a point lies on edge e.
    function room(e, s, sign) { return sign > 0 ? [e[0] - s, e[1] - s] : [s - e[1], s - e[0]]; }
    function holds(o, x) { return o.x <= x.x + 0.5 && o.y <= x.y + 0.5 && o.x + o.w >= x.x + x.w - 0.5 && o.y + o.h >= x.y + x.h - 0.5; }
    for (var k = 0; k < 2; k++) {
      var j = 1 - k, lo = [a.x, a.y], hi = [a.x + a.w, a.y + a.h], LO = [b.x, b.y], HI = [b.x + b.w, b.y + b.h];
      var from = hi[k] < LO[k] ? hi[k] : HI[k] < lo[k] ? lo[k] : null, to = hi[k] < LO[k] ? LO[k] : HI[k];
      var g = from === null ? 0 : Math.abs(to - from);
      if (from === null || g <= widest + 1e-6) continue;
      var ea = edge(lo[j], hi[j], corner(a)), eb = edge(LO[j], HI[j], corner(b));
      var u0 = Math.max(ea[0], eb[0]), u1 = Math.min(ea[1], eb[1]), middle = (LO[j] + HI[j]) - (lo[j] + hi[j]);
      // Where the sides face each other, the stretches of each that no third part faces across the gap.
      var clearA = ea.slice(), clearB = eb.slice();
      if (u0 <= u1) others.forEach(function (o) {
        if (holds(o, a) || holds(o, b)) return;
        var o0 = k ? o.y : o.x, o1 = k ? o.y + o.h : o.x + o.w, p0 = j ? o.y : o.x, p1 = j ? o.y + o.h : o.x + o.w;
        if (p0 < u1 - 1e-6 && p1 > u0 + 1e-6) return;
        // One level with a's side faces b's, and one level with b's faces a's.
        [[clearB, from], [clearA, to]].forEach(function (pair) {
          if (o0 > pair[1] + 0.5 || o1 < pair[1] - 0.5) return;
          if (p1 <= u0 + 1e-6) pair[0][0] = Math.max(pair[0][0], p1); else pair[0][1] = Math.min(pair[0][1], p0);
        });
      });
      var sign = middle > 1e-6 ? 1 : middle < -1e-6 ? -1 : left[j] < 0 ? -1 : 1, want = 4 + 0.6 * (60 - g);
      // Ends keep to those stretches, or to the whole sides when that leaves an arrow under 24 px long.
      for (var pass = 0, found = null; pass < 2 && !(found && found.long); pass++) {
        var onA = pass ? ea : clearA, onB = pass ? eb : clearB, s = (u0 + u1) / 2, w, v, heads, ends, shortest;
        if (both) {
          // The reverse arrow's head lies at -back, on a; each head goes as far as its own side has room.
          if (u0 <= u1) s = clamp(sign > 0 ? (onA[0] + onB[1]) / 2 : (onB[0] + onA[1]) / 2, u0, u1);
          var tails = room(onA, s, sign), tailsBack = room(onB, s, -sign), headsBack = room(onA, s, -sign);
          heads = room(onB, s, sign);
          w = clamp(0, Math.max(tails[0], tailsBack[0]), Math.min(tails[1], tailsBack[1]));
          v = Math.min(heads[1], Math.max(heads[0], 8 - w, w + want));
          var back = Math.min(headsBack[1], Math.max(headsBack[0], 8 - w, w + want));
          shortest = Math.min(v, back) - w;
          if (shortest < 1) continue;
          ends = [w, v, -w, -back];
        } else {
          var t = room(onA, s, sign), length = clamp(want, (heads = room(onB, s, sign))[0] - t[1], heads[1] - t[0]);
          w = clamp(-length / 2, Math.max(t[0], heads[0] - length), Math.min(t[1], heads[1] - length));
          v = w + length; shortest = length;
          if (length < 1) continue;
          ends = [w, v];
        }
        ends = ends.map(function (o) { return s + sign * o; });
        var x0 = [], x1 = [];
        x0[j] = Math.min.apply(null, ends) + 1e-6; x1[j] = Math.max.apply(null, ends) - 1e-6;
        x0[k] = Math.min(from, to) + 1e-6; x1[k] = Math.max(from, to) - 1e-6;
        if (others.some(function (o) {
          return !holds(o, a) && !holds(o, b) && o.x < x1[0] && o.x + o.w > x0[0] && o.y < x1[1] && o.y + o.h > x0[1];
        })) continue;
        var tail = [], head = [], bend = [];
        tail[j] = s + sign * w; tail[k] = from; head[j] = bend[j] = s + sign * v; head[k] = to;
        bend[k] = (from + to) / 2;
        found = {run: [tail, bend, head], long: Math.hypot(g, shortest) >= 24};
      }
      if (found) { best = found.run; widest = g; }
    }
    return best;
  }

  // The radius drawPart rounds a box's corners by.
  function corner(box) { return clamp(Math.min(box.w, box.h) * 0.05, 1.5, 10); }
  // A point on a box's edge, moved along it clear of the corners drawPart rounds. A point on a corner takes the edge
  // running more the way `left` does, or the upright edge when `left` runs as much across as down, both to within
  // rounding, so the choice holds while the camera moves.
  function alongEdge(box, point, left) {
    var c = [box.x + box.w / 2, box.y + box.h / 2];
    var across = Math.abs(point[0] - c[0]) / (box.w / 2), down = Math.abs(point[1] - c[1]) / (box.h / 2);
    var tie = Math.abs(across - down) <= 1e-9, upright = Math.abs(left[1]) - Math.abs(left[0]) > -1e-9;
    var i = across - down > 1e-9 || (tie && upright) ? 1 : 0;
    var lo = (i ? box.y : box.x) + corner(box), hi = (i ? box.y + box.h : box.x + box.w) - corner(box), moved = point.slice();
    moved[i] = clamp(point[i], Math.min(lo, hi), Math.max(lo, hi));
    return moved;
  }
  function edgeToward(box, point) {
    var c = [box.x + box.w / 2, box.y + box.h / 2], dx = point[0] - c[0], dy = point[1] - c[1];
    var s = Math.min(dx ? box.w / 2 / Math.abs(dx) : Infinity, dy ? box.h / 2 / Math.abs(dy) : Infinity, 1);
    return [c[0] + dx * s, c[1] + dy * s];
  }
  // A part's own results: status tiles while small, then cards with their titles and the links between them.
  function drawCommunity(record) {
    var view = record.view, first = view.cards[record.results[0]], shown = 0;
    var text = !!first && first.w * camera.k >= CARD_TEXT_W;
    record.results.forEach(function (id) { if (drawCard(model.results.get(id), view, text)) shown++; });
    if (!text) return shown > 0;
    var selected = state.selected && model.results.get(state.selected) && model.results.get(state.selected).home === record.id ? state.selected : null;
    function titleOf(id) { var entry = model.results.get(id); return plain(entry ? entry.row.title : id); }
    // The selected result's implied links are faint, as in its local graph.
    view.routes.concat(selected ? view.implied.filter(function (route) { return route.from === selected || route.to === selected; }) : [])
      .forEach(function (route, index) {
        if (!route.points || !routeVisible(route.points)) return;
        var involved = selected && (route.from === selected || route.to === selected), implied = index >= view.routes.length;
        var path = keep(cardRouteLayer, "croute:" + route.from + ">" + route.to, "path", {
          d: routePath(route.points, route.radius),
          class: "pm-route pm-card-route" + (route.kind === "proof" ? " pm-proof" : "") + (involved ? " pm-involved" : "") + (implied ? " pm-implied" : "") + (selected && !involved ? " pm-dimmed" : ""),
          "stroke-width": involved ? 2 : 1.25, "marker-end": arrow(involved), "marker-start": route.both ? arrow(involved) : "none"});
        setText(path.firstChild || path.appendChild(svg("title")), linkWords(route, titleOf) + (implied ? LEFT_OUT : ""));
        if (involved && !route.both && !implied) keep(cardRouteLayer, "cflow:" + route.from + ">" + route.to, "path", {d: path.getAttribute("d"), class: "pm-route pm-involved pm-flowing"});
      });
    return shown > 0;
  }
  // The links an open part's children show at rest, the few the layout keeps of the many between them (partDag), each
  // from a child to what uses it, as wide as the layout spaced it for (clearRoutes). Their strokes keep those widths in
  // pixels as the camera pulls back and their lanes close up, so they show only once the camera is close enough that no
  // two of them run together (routeZoom), as it always is at the part's fit. Where the part a reader picks, or opens
  // with a second click, draws an arrow for one of its links (drawLinks, `arrowed`), that link goes here. A pick turns
  // the other parts' links faint behind, drawn in a pale colour rather than translucent, since the paths of a trunk
  // share pixels and would add up; an opened part's links between its children stay as they are. A selected result
  // shows its own links, so none show here. partDag keeps one side of a pair linked both ways, so each has one head.
  function drawPartRoutes(record, arrowed) {
    // The slack keeps them at the part's fit, where opening it lands, whatever the rounding.
    if (state.selected || camera.k * (1 + 1e-9) < record.routeZoom) return;
    var picked = state.picked, own = picked || (state.opened && viewPart() === part(state.opened) ? state.opened : null);
    function titleOf(id) { var p = part(id); return plain(p ? p.summary.title : id); }
    record.routes.forEach(function (route) {
      var mine = route.from === own ? "used-by:" + route.to : route.to === own ? "uses:" + route.from : null;
      if (!route.points || mine && arrowed.has(mine) || !routeVisible(route.points)) return;
      var faint = picked && !mine;
      var path = keep(cardRouteLayer, "proute:" + route.from + ">" + route.to, "path", {
        d: routePath(route.points, route.radius),
        class: "pm-route pm-part-route" + (route.kind === "proof" ? " pm-proof" : "") + (faint ? " pm-dimmed" : ""),
        "stroke-width": route.width.toFixed(2), "marker-end": faint ? "url(#pm-arrow-faint)" : arrow(false)});
      setText(path.firstChild || path.appendChild(svg("title")), linkWords(route, titleOf));
    });
  }
  // A card's text, in pixels: padding, the title's lines 17 apart from a baseline 13 below the padding, and a status
  // line 18 below the last when there is one.
  function cardTextHeight(lines, meta) { return 2 * 10 + 13 + 17 * (lines - 1) + 4 + (meta ? 18 : 0); }
  function wholeTitle(title, width) { return wrap(plain(title), Math.max(4, Math.floor((width - 20) / CARD_EM)), Infinity); }
  // A card with a `whole` title, the local graph's focus, has every line of it and its status line under it, centred. A
  // formula's lines can't be counted ahead, so a whole formula title starts at the top and takes as many lines as the
  // card holds above its status line, which stays at the foot.
  function drawCard(entry, view, text, whole) {
    if (!entry || !entry.box) return false;
    var b = screenBox(entry.box);
    if (!onScreen(b) || b.w < 1) return false;
    var row = entry.row, isSelected = row.id === state.selected;
    var dim = (state.related ? !state.related.results.has(row.id) : state.facets && row.facet && !state.facets.has(row.facet)) ||
      Boolean(statuses && tracked() && !statuses.has(row.status));
    // A card still flying to its place is hidden there, its text too.
    var arriving = Boolean(pull && pull.arriving.has(row.id));
    var holder = keep(resultLayer, "result:" + row.id, "g", {
      class: "pm-result pm-" + group(row.status) + (text ? " pm-card" : "") + (isSelected ? " pm-selected" : "") +
        (row.id === reading && !isSelected ? " pm-reading" : "") + (dim ? " pm-dimmed" : "") + (arriving ? " pm-arriving" : ""),
      tabindex: 0, role: "button", "aria-label": [plain(row.title), standing(row)].filter(Boolean).join(", "), "data-result": row.id});
    var card = holder.firstChild || holder.appendChild(svg("rect"));
    placeRect(card, b);
    card.setAttribute("rx", clamp(b.w * 0.04, 1, 8));
    if (!holder.querySelector("title")) holder.appendChild(svg("title")).textContent = plain(row.title);
    if (!text) return true;
    var pad = 10, width = b.w - 2 * pad, cls = (dim ? " pm-dimmed" : "") + (arriving ? " pm-arriving" : ""), most = whole ? Infinity : b.h >= 58 ? 2 : 1;
    var lines = whole ? wholeTitle(row.title, b.w) : wrap(plain(row.title), Math.max(4, Math.floor(width / CARD_EM)), most);
    // The card's fill says it is finished, the common case; the status line names any other status, or where the
    // project tracks no Lean, the result's kind, then its links outside its box, both ways.
    var stub = view.stubs[row.id], chars = Math.max(4, Math.floor(width / CARD_META_EM));
    var meta = b.h < 52 ? "" : wholeParts([group(row.status) === "done" ? "" : standing(row),
      stub && stub.usedBy ? "used " + num(stub.usedBy) + "× elsewhere" : "",
      stub && stub.uses ? "uses " + num(stub.uses) + " elsewhere" : ""], chars);
    var tex = hasMath(row.title), centred = whole && !tex;
    var top = centred ? b.y + Math.max(0, (b.h - cardTextHeight(lines.length, meta)) / 2) : b.y;
    if (whole && tex) most = Math.max(1, Math.floor((b.h - cardTextHeight(1, meta)) / 17) + 1);
    if (tex) mathTitle("ct:" + row.id, row.title, "pm-card-title" + cls, b.x + pad, top + pad + 13, width, 13, 17, most);
    else lines.forEach(function (line, index) {
      setText(keep(labelLayer, "ct:" + row.id + ":" + index, "text", {x: b.x + pad, y: top + pad + 13 + index * 17, class: "pm-card-title" + cls}), line);
    });
    if (meta) {
      var metaY = centred ? top + pad + 13 + 17 * (lines.length - 1) + 18 : b.y + b.h - pad;
      setText(keep(labelLayer, "cm:" + row.id, "text", {x: b.x + pad, y: metaY, class: "pm-card-meta" + cls}), clip(meta, chars));
    }
    return true;
  }
  // A status line's parts, joined up to the first that does not fit in chars, so each shows whole or not at all and
  // none without those before it; a first part longer than the line is cut where it is drawn.
  function wholeParts(parts, chars) {
    var line = "";
    for (var texts = parts.filter(Boolean), i = 0; i < texts.length; i++) {
      if (line && line.length + 3 + texts[i].length > chars) break;
      line = line ? line + " · " + texts[i] : texts[i];
    }
    return line;
  }
  // Titles and progress in each box's header band, where the layout module finds room for them. A closed tile's title
  // wraps down the tile, up to the lines the module allows. A title the module puts over a box's content (its band still
  // too thin, the box running above the stage, or the title moved below another) sits on a backdrop in the box's fill.
  function drawLabels(slots) {
    slots.forEach(function (slot) {
      var own = /#results$/.test(slot.id), record = part(own ? slot.id.slice(0, -"#results".length) : slot.id);
      if (!record) return;
      var cls = state.related && !state.related.parts.has(record.id) ? " pm-dimmed" : "";
      var count = own ? record.results.length : 0, short = num(count) + (count === 1 ? " result" : " results");
      // A part's own results say whose they are when the line has room, and just how many when it does not.
      var long = short + " directly in " + plain(record.summary.title);
      var title = own ? (!slot.compact && long.length * L.constants.TITLE_EM <= slot.w ? long : short) : plain(record.summary.title);
      if (slot.overlay) {
        var b = screenBox(own ? record.ownBox : record.box), backdrop = keep(backdropLayer, "lb:" + slot.id, "rect", {
          class: "pm-backdrop pm-backdrop-" + (own ? "open" : isOpen(record, b) ? "open" : tileKind(record.summary.status)) + cls, rx: 6});
        placeRect(backdrop, {x: b.x + 1, y: slot.y + 1, w: b.w - 2, h: slot.band});
      }
      var tex = !own && hasMath(record.summary.title);
      if (slot.compact) {
        if (tex) mathTitle("lc:" + slot.id, record.summary.title, "pm-title pm-compact" + cls, slot.x, slot.baseline, slot.w, 13, L.constants.COMPACT_LINE, slot.lines);
        else wrap(title, Math.max(3, Math.floor(slot.w / COMPACT_EM)), slot.lines).forEach(function (line, index) {
          setText(keep(labelLayer, "lc:" + slot.id + ":" + index, "text", {x: slot.x, y: slot.baseline + index * L.constants.COMPACT_LINE,
            class: "pm-title pm-compact" + cls}), line);
        });
        return;
      }
      // The title as large as its room allows, from 15 to 30 px: the band of an open part, the top half of a closed
      // tile, or the band a held title keeps. At 15 px it keeps the layout module's lines and baseline.
      var box = screenBox(own ? record.ownBox : record.box), shut = !own && !isOpen(record, box);
      var room = shut && !slot.overlay ? box.h / 2 : slot.band, meta = slot.detail !== "title" && !own;
      // A box running off the left of the stage keeps its title on screen, inside the box.
      var x = slot.x, width = slot.w;
      if (slot.x < 12 && slot.x + slot.w - 12 >= 80) { x = 12; width = slot.x + slot.w - 12; }
      function perLine(size) { return Math.max(4, Math.floor(width / (L.constants.TITLE_EM * size / 15))); }
      function stepOf(size) { return size === 15 ? L.constants.LINE : Math.round(size * 1.2); }
      // The last line's descenders stay inside the room, clear of the parts below an open band.
      function mostOf(size) { return size === 15 ? slot.lines : Math.max(1, Math.floor((room - (meta ? 22 : Math.ceil(size / 4))) / stepOf(size))); }
      function fits(size) {
        var n = perLine(size);
        return title.split(/[ \t\n]+/).every(function (word) { return word.length <= n; }) && wrap(title, n, 99).length <= mostOf(size);
      }
      // As large as the room allows, then smaller until the whole title fits; at 15 px a long one is clipped.
      var size = slot.overlay && !slot.held ? 15 : Math.round(clamp(Math.min(room * 0.4, width / 7), 15, 30));
      while (size > 15 && !fits(size)) size--;
      var step = stepOf(size), most = mostOf(size);
      var lines = most > 1 ? wrap(title, perLine(size), most) : [clip(title, perLine(size))];
      var y = size === 15 ? slot.baseline : slot.y + Math.round(size * 1.2);
      if (tex) mathTitle("lt:" + slot.id, record.summary.title, "pm-title" + (shut ? " pm-halo" : "") + cls, x, y, width, size, step, lines.length);
      else lines.forEach(function (line, index) {
        setText(keep(labelLayer, "lt:" + slot.id + ":" + index, "text", {x: x, y: y + index * step,
          class: "pm-title" + (shut ? " pm-halo" : "") + cls, style: size === 15 ? "" : "font-size:" + size + "px"}), line);
      });
      if (!meta) return;
      // How many results, and a bar for how far along they are.
      var metaY = y + (lines.length - 1) * step + 18, words = num(record.summary.results) + (record.summary.results === 1 ? " result" : " results");
      setText(keep(labelLayer, "lm:" + slot.id, "text", {x: x, y: metaY, class: "pm-meta" + (shut ? " pm-halo" : "") + cls}), clip(words, Math.floor(width / META_EM)));
      var barX = x + words.length * META_EM + 8, barW = Math.min(90, x + width - barX);
      if (barW >= 24 && tracked()) progressBar("lp:" + slot.id, barX, metaY - 6, barW, record.summary.status, cls);
    });
  }
  function progressBar(key, x, y, width, status, cls) {
    var counts = mix(status), total = counts.done + counts.progress + counts.planned || 1, at = x;
    ["done", "progress", "planned"].forEach(function (kind) {
      var w = width * counts[kind] / total;
      keep(labelLayer, key + ":" + kind, "rect", {x: at.toFixed(1), y: y.toFixed(1), width: Math.max(0, w).toFixed(1), height: 5, class: "pm-seg pm-seg-" + kind + cls});
      at += w;
    });
  }
  // Zoomed into a gap, the stage would be blank under the pinned title: say where the reader is and how to get out.
  var HINT = "Click a part to see its links, again to go inside; Escape goes back up. Pinch or Control-scroll to zoom.";
  function explainEmpty(drawn) {
    var record = viewPart(), text = state.error || HINT;
    if (!state.error && record && record.id !== ROOT && record.data && !state.selected) {
      var inside = record.kids.some(function (id) { return drawn.has(id); }) || drawn.has(record.id + "#results");
      if (!inside && (record.kids.length || record.results.length)) text = "You are between the parts of " + plain(record.summary.title) + ". Zoom out" + (embedded ? "." : ", or choose a part in the reading pane.");
    }
    if (hint.textContent !== text) hint.textContent = text;
    hint.classList.toggle("pm-hint-strong", text !== HINT);
    // In the book the general hint is for the whole project; inside a part or beside a result it would sit on the cards.
    hint.hidden = embedded && text === HINT && (Boolean(state.selected) || Boolean(record && record.id !== ROOT));
  }
  // Once the part the view is in has its header band scrolled off, its title stays pinned to the top of the stage.
  function pinned() {
    var record = viewPart();
    if (!record || record.id === ROOT || !record.box) return null;
    var b = screenBox(record.box), band = (record.box.band || L.constants.BAND) * (record.box.unit || 1) * camera.k;
    // The title line sits at the top of the band, however tall the band has grown: pin once that line is off the stage.
    return b.y + Math.min(30, band / 2 + 6) >= 12 || b.y + b.h < 60 ? null : record;
  }
  // A list entry's title: its formulas for the site's MathJax where that runs, else plain text. The list typesets them.
  function titled(node, text) {
    if (!hasMath(text)) { node.textContent = plain(text); return node; }
    return withMath(node, text);
  }
  function drawPin(record) {
    pin.hidden = !record;
    if (!record) return;
    if (pin.dataset.part !== record.id) {
      pin.dataset.part = record.id;
      pin.replaceChildren(titled(el("strong"), record.summary.title));
      if (tracked()) pin.append(el("span", "", progressText(record.summary)));
      if (hasMath(record.summary.title)) typesetHidden(pin);
    }
  }

  // ---------------------------------------------------------------- selection and relationships
  // Informal links ride beside the counted ones: listed in the panel, never weighed or highlighted.
  function relationsOf(id) {
    var entry = model.results.get(id), owner = entry && part(entry.home);
    var uses = [], usedBy = [], informalUses = [], informalUsedBy = [], outside = new Map();
    var rel = {uses: uses, usedBy: usedBy, informalUses: informalUses, informalUsedBy: informalUsedBy, outside: outside};
    if (!owner || !owner.data) return rel;
    (owner.data.outside || []).forEach(function (row) { outside.set(row[0], row); });
    (owner.data.result_edges || []).concat(owner.data.boundary_edges || []).forEach(function (edge) {
      if (edge[0] === id) uses.push({id: edge[1], weight: edge[2] + edge[3], statement: edge[2] > 0});
      else if (edge[1] === id) usedBy.push({id: edge[0], weight: edge[2] + edge[3], statement: edge[2] > 0});
    });
    (owner.data.informal_edges || []).forEach(function (edge) {
      if (edge[0] === id) informalUses.push({id: edge[1], informal: true});
      else if (edge[1] === id) informalUsedBy.push({id: edge[0], informal: true});
    });
    return rel;
  }
  // A selection keeps its relatives and every part they live in at full strength; the rest of the map dims.
  function relatedSets(id) {
    var rel = relationsOf(id), results = new Set([id]), parts = new Set();
    function addChain(chain) { chain.forEach(function (p) { parts.add(p); }); }
    var entry = model.results.get(id);
    if (entry) addChain(chainOf(entry.home));
    rel.uses.concat(rel.usedBy).forEach(function (item) {
      results.add(item.id);
      var other = model.results.get(item.id), outside = rel.outside.get(item.id);
      if (other) addChain(chainOf(other.home)); else if (outside) addChain(outside[2]);
    });
    return {results: results, parts: parts};
  }
  function select(id, options) {
    options = options || {};
    var leaving = viewState();
    if (id) state.picked = null;
    deselected = !id && !state.picked && inView(model.results.get(state.selected)) ? state.selected : null;
    state.selected = id;
    state.related = id ? relatedSets(id) : null;
    // Embedded, the book's reading pane opens the result's page; a result the book sent is not sent back.
    if (embedded) {
      if (id && id !== fromBook) {
        fromBook = id;
        host.dispatchEvent(new CustomEvent("autoform-map-select", {bubbles: true, detail: {id: id, history: "push", focus: options.focus === false ? false : "reading"}}));
      }
    }
    else if (id) showResult(id);
    if (!id) showPart(currentPart());
    if (options.history !== false) remember(options.replace, leaving);
    schedule();
  }

  // ---------------------------------------------------------------- arriving somewhere
  // Each navigation takes a number; one whose files arrive after a newer navigation began gives way to it.
  var navEpoch = 0;
  function navigation() { endPull(); state.error = null; state.opened = null; return ++navEpoch; }
  function ensureChain(chain) {
    return chain.reduce(function (promise, id, index) {
      return promise.then(function () {
        if (!part(id)) {
          var row = model.search && model.search.partById.get(id);
          if (!row) throw new Error("Unknown part " + id);
          register({id: id, title: row[1], results: 0, status: {}, parts: 0, api: [], api_total: 0, imports_total: 0, file: row[2]},
            index ? chain[index - 1] : ROOT);
        }
        return load(id);
      });
    }, Promise.resolve());
  }
  function partChainFromSearch(position) {
    var rows = model.search.data.parts, chain = [];
    for (var at = position; at >= 0; at = rows[at][3]) chain.unshift(rows[at][0]);
    return chain;
  }
  // Any part, loaded or not, with its chain loaded: search knows every part's chain. A part's own results are a part
  // once that part has loaded (ownPart).
  function ensurePart(id) {
    if (part(id)) return ensureChain(chainOf(id));
    if (/#results$/.test(id)) {
      return ensurePart(id.slice(0, -"#results".length)).then(function () { if (!part(id)) throw new Error("Unknown part " + id); });
    }
    return loadSearch().then(function () {
      var row = model.search.partById.get(id);
      if (!row) throw new Error("Unknown part " + id);
      return ensureChain(partChainFromSearch(model.search.data.parts.indexOf(row)));
    });
  }
  function goToPart(id, options) {
    // An address the map no longer knows, as an old link names one, goes where it went (livePart), unless the reader
    // has gone somewhere else while search loads: a navigation, like any other, gives way to a newer one.
    if (!knownPart(id) && !/#results$/.test(id)) {
      var asked = navigation();
      return loadSearch().then(function () {
        if (asked !== navEpoch) return;
        var live = livePart(id);
        if (!live) throw new Error("Unknown part " + id);
        return goToPart(live, options);
      });
    }
    // The book showing the opened part again, as when its stage turns, keeps it opened, while its file loads too. Its
    // own results opened are on its page (tell), so the book showing that page keeps them opened.
    if (state.opened && state.opened === id + "#results") id = state.opened;
    var open = state.opened === id, epoch = navigation();
    if (open) state.opened = id;
    return ensurePart(id).then(function () { if (epoch === navEpoch) return flyToPart(id, Object.assign({}, options, {epoch: epoch, open: open})); });
  }
  // One click picks a part where it is: the reading pane and the map show what it builds on and what uses it. The
  // neighbours' parts load too, so the map can draw an arrow to each.
  function pick(id) {
    navigation(); leaveLocal();
    state.picked = id; shownPart = null;
    select(null, {history: false});
    return load(id).then(function () {
      shownPart = null; schedule();
      var links = part(id) && part(id).data && part(id).data.links;
      if (!links) return;
      return Promise.all(links.uses.concat(links.used_by).map(function (row) {
        return part(row[0]) && part(row[0]).box ? null : ensurePart(row[0]).then(schedule, function () { /* the pane still lists it */ });
      }));
    });
  }
  function unpick() { if (state.picked) { state.picked = null; shownPart = null; schedule(); } }
  // From a list: the part where it sits among its siblings, picked, with the view widened to take in its neighbours.
  function showInContext(id) {
    var epoch = navigation();
    return ensurePart(id).then(function () {
      if (epoch !== navEpoch) return;
      var record = part(id), parent = part(record.parent);
      state.focusPart = parent ? parent.id : ROOT;
      var leaving = viewState(), picking = pick(id);
      epoch = navEpoch;
      remember(false, leaving);
      return picking.then(function () { if (epoch === navEpoch) flyToNeighbourhood(record, parent); });
    });
  }
  // Never so far out that the picked part is narrower than this on screen (px): far neighbours' arrows run off the stage.
  var PICKED_MIN_W = 100;
  function flyToNeighbourhood(record, parent) {
    var area = parent && parent.id !== ROOT ? L.contentOf(parent.box) : part(ROOT).box, links = record.data && record.data.links;
    var x0 = area.x, y0 = area.y, x1 = area.x + area.w, y1 = area.y + area.h;
    (links ? links.uses.concat(links.used_by) : []).forEach(function (row) {
      var box = part(row[0]) && part(row[0]).box;
      if (!box) return;
      x0 = Math.min(x0, box.x); y0 = Math.min(y0, box.y); x1 = Math.max(x1, box.x + box.w); y1 = Math.max(y1, box.y + box.h);
    });
    var wide = {x: x0, y: y0, w: x1 - x0, h: y1 - y0}, k = Math.max(fitK(wide, 0.92), Math.min(fitK(area), PICKED_MIN_W / record.box.w));
    // Close enough that every part around it opens, so the picked part has a tile of its own for its arrows: a hair past
    // the zoom where each opens, so that rounding, in the flight too, cannot leave one closed.
    chainOf(record.parent).forEach(function (id) {
      var around = part(id);
      if (!around.kidW) return;
      k = Math.max(k, (1 + 1e-9) * Math.max(KID_LABEL_W / around.kidW, OPEN_W / around.box.w, OPEN_H / around.box.h));
    });
    // Aim at the middle of the neighbourhood, moved only as far as keeps the picked part on the stage.
    var at = centerOf(wide), b = record.box, halfW = size.w / 2 / k, halfH = size.h / 2 / k, margin = 40 / k;
    flyTo({x: clamp(at[0], b.x + b.w + margin - halfW, b.x - margin + halfW), y: clamp(at[1], b.y + b.h + margin - halfH, b.y - margin + halfH), k: k});
  }
  // Back from a part opened this way returns to the reading pane as it was, though the pane changes before the part loads.
  function leaveFor(id) {
    var leaving = viewState();
    select(null, {history: false});
    return flyToPart(id, {leaving: leaving});
  }
  function flyToPart(id, options) {
    options = options || {};
    var epoch = options.epoch || navigation();
    if (state.picked) { state.picked = null; shownPart = null; }
    // Opened from the start, so the book showing the part while its file loads keeps it opened (goToPart).
    if (options.open) state.opened = id;
    return ensureChain(chainOf(id)).then(function () {
      if (epoch !== navEpoch) return;
      var record = part(id);
      leaveLocal();
      state.focusPart = id;
      state.opened = options.open ? id : null;
      if (options.open) openedAt = opening(record);
      if (options.history !== false) remember(options.replace, options.leaving);
      flyToContent(record);
      showPart(record);
    });
  }
  function arrive(resultId, chain, options) {
    options = options || {};
    var epoch = options.epoch || navigation();
    return ensureChain(chain).then(function () {
      if (epoch !== navEpoch) return;
      var homeId = chain[chain.length - 1], record = part(homeId), entry = model.results.get(resultId);
      if (!entry || !entry.box) throw new Error("Result not found in its part: " + resultId);
      leaveLocal();
      state.focusPart = homeId;
      var leaving = viewState();
      select(resultId, {history: false});
      if (options.history !== false) remember(options.replace, leaving);
      if (entry.box.w > 0 && entry.box.h > 0) flyTo(cardCamera(entry, record)); else flyToContent(record);
      live.textContent = "Showing " + plain(entry.row.title);
    });
  }
  // Close enough that the result's card carries its title, with as much of its part around it as fits. The card sits in
  // the upper third, under the pinned title, so its part's band scrolls off and more of its neighbours show below it. A
  // card the layout left without area gets its part's view instead of an endless zoom.
  function cardCamera(entry, home) {
    var at = centerOf(entry.box), k = Math.max(fitK(L.contentOf(home.box)), (CARD_TEXT_W * 1.9) / entry.box.w);
    return {x: at[0], y: at[1] + size.h * 0.2 / k, k: k};
  }
  // A result the map has not loaded yet (from a list in the reading pane): find its path through search.
  function arriveById(resultId, options) {
    var entry = model.results.get(resultId), epoch = navigation();
    options = Object.assign({}, options, {epoch: epoch});
    if (entry) return arrive(resultId, chainOf(entry.home), options);
    return loadSearch().then(function () {
      if (epoch !== navEpoch) return;
      var hit = model.search.byId.get(resultId);
      if (!hit) {
        // An address the map no longer knows goes where it went: to a result, or else to the nearest part it was in.
        var to = movedId(resultId, true);
        if (to && model.search.byId.has(to)) return arriveById(to, options);
        var near = livePart(to || resultId);
        if (near) return goToPart(near, options);
        throw new Error("Unknown result " + resultId);
      }
      return arrive(resultId, partChainFromSearch(hit[2]), options);
    });
  }

  // ---------------------------------------------------------------- a result's local graph
  // Every result's uses, by search.json's rows, read when a local graph first opens.
  function loadGraph() {
    if (!model.graphLoading) {
      model.graphLoading = fetchJSON("relations.json").then(function (data) { model.graph = LG.graph(data); return model.graph; },
        function (error) { model.graphLoading = null; throw error; });
    }
    return model.graphLoading;
  }
  // The one way into a result's local graph, so another control could open it instead: a click on a result's card
  // opens it at level 1 (activate), and a click on a card inside it moves the focus there at the same level. The
  // result is selected as a click selects it, so the book or the reading pane shows it.
  function openLocal(id, level, options) {
    options = options || {};
    // The opened part outlasts the navigation, so a second card pressed while the first one's graph loads keeps it too.
    var opened = state.opened, epoch = navigation(), leaving = viewState();
    state.opened = opened;
    // page: the book's page then, which the book going back to restores the map; stage: the shape the world was packed
    // for then.
    var before = options.before || (state.local ? state.local.before : {camera: settled(), selected: state.selected,
      focusPart: state.focusPart, view: viewPart() ? viewPart().id : null, picked: state.picked, opened: opened,
      openedAt: openedAt && openedAt.id === opened ? openedAt : null, page: embedded ? book.getAttribute("data-map-start") || "" : null,
      stage: {w: stageSize.w, h: stageSize.h}});
    return Promise.all([loadSearch(), loadGraph()]).then(function () {
      if (epoch !== navEpoch) return;
      // The two files go by row, so a pair from two builds, as when the site was deployed between the two downloads,
      // opens no graph, and the click selects the result instead.
      if (!model.graph.digest || model.graph.digest !== model.search.data.rows_sha256 || model.graph.n !== model.search.rows.length) {
        throw new Error("relations.json and search.json are from different builds");
      }
      var row = model.search.rowOf.get(id);
      if (row === undefined) throw new Error("Unknown result " + id);
      var chain = partChainFromSearch(model.search.rows[row][2]);
      return ensureChain(chain).then(function () {
        if (epoch !== navEpoch) return;
        var levels = LG.levels(model.graph, row), view = levels.views[levelShown(levels, level) - 1], fromPanel = false;
        carry(function () {
          // first: the result it opened on, which Back in the book leaves for the map.
          state.local = {id: id, level: level, levels: levels, view: view, layout: localLayout(view), before: before,
            first: state.local ? state.local.first : id};
          state.focusPart = chain[chain.length - 1];
          select(id, {history: false});
          // The map's dimming of what the selection does not touch has nothing to say here.
          state.related = null;
          if (options.history !== false) remember(options.replace, leaving);
          fromPanel = localPanel.contains(document.activeElement);
          showLocalPanel();
          jumpTo(options.camera || localCamera());
        });
        // A chip pressed from the keyboard went with the panel it was in: focus goes to the new focus's card.
        if (fromPanel && !localPanel.contains(document.activeElement)) focusCard(id);
        live.textContent = localWords();
      });
    });
  }
  // The level chosen carries over from result to result. Where it draws nothing more than the level below it, the
  // highest level under it that adds something is drawn, and pressed.
  function levelShown(levels, level) {
    while (!levels.adds[level - 1]) level--;
    return level;
  }
  function setLevel(level) {
    var local = state.local;
    if (!local || local.level === level) return;
    // Pressing the level drawn in place of the chosen one makes it the choice, and the graph stays as it is.
    if (local.view.level === level) {
      state.local = Object.assign({}, local, {level: level});
      remember(true);
      return;
    }
    navigation();
    var view = local.levels.views[level - 1];
    carry(function () {
      state.local = Object.assign({}, local, {level: level, view: view, layout: localLayout(view)});
      remember(true);
      showLocalPanel();
      jumpTo(localCamera());
    });
    live.textContent = localWords();
  }
  // Escape: the map as it was before the local graph opened, with its camera and selection, the cards flying home.
  // Where the world was packed again for a turned stage since, that camera looks at something else: the map goes to the
  // selection, the pick or the part the view was in instead. Focus in the panel, or on a card the map does not draw,
  // goes to the selection's card or the map.
  function closeLocal(options) {
    options = options || {};
    var before = state.local.before, leaving = viewState(), active = document.activeElement;
    var refocus = localPanel.contains(active) || resultLayer.contains(active);
    var home = !before.stage || before.stage.w === stageSize.w && before.stage.h === stageSize.h;
    var selected = "selected" in options ? options.selected : before.selected;
    navigation();
    var change = function () {
      leaveLocal();
      state.focusPart = before.focusPart || null;
      state.picked = before.picked && part(before.picked) ? before.picked : null; shownPart = null;
      state.opened = before.opened && part(before.opened) ? before.opened : null;
      if (state.opened) openedAt = home ? before.openedAt || null : opening(part(state.opened));
      selected = selected && model.results.has(selected) ? selected : null;
      select(selected, {history: false, focus: false});
      if (options.history !== false) remember(false, leaving);
      var entry = selected && model.results.get(selected), picked = state.picked && part(state.picked), at = part(state.focusPart || before.view);
      if (home) jumpTo(before.camera);
      else if (entry && entry.box && entry.box.w > 0 && part(entry.home)) jumpTo(cardCamera(entry, part(entry.home)));
      else if (picked) flyToNeighbourhood(picked, part(picked.parent));
      else if (at && at.id !== ROOT) flyToContent(at);
      else fitProject(true);
    };
    if (home) carry(change); else change();
    if (refocus) focusCard(selected);
  }
  function focusCard(id) {
    var node = id && keyed.get("result:" + id);
    (node && node.isConnected ? node : canvas).focus({preventScroll: true});
  }
  // Going anywhere else on the map closes the local graph, with the camera back where the map was, so the map never
  // draws at the graph's camera and a flight starts from the map.
  function leaveLocal() {
    if (!state.local) return;
    // The graph's history entry keeps the graph's camera, which remember() leaves there, so Back draws it as it was.
    var entry = !embedded && history.state;
    if (entry && entry.pm && entry.local && entry.local.id === state.local.id) {
      try { history.replaceState(Object.assign({}, entry, {camera: settled()}), ""); } catch (_e) { /* ignore */ }
    }
    camera = Object.assign({}, state.local.before.camera);
    state.local = null; localPanel.hidden = true;
  }
  // The camera at once, as flyTo leaves it when motion is reduced; around a local graph, carry moves the cards instead.
  function jumpTo(target) {
    if (flight) { cancelAnimationFrame(flight.frame); flight = null; }
    clearTimeout(cameraTimer);
    try { if (!embedded && history.state && history.state.pm) history.replaceState(Object.assign({}, history.state, {camera: target}), ""); } catch (_e) { /* ignore */ }
    camera = {x: target.x, y: target.y, k: target.k};
    render(); rememberCamera();
  }
  // Opening a local graph, moving it, changing its level and closing it carry the result cards across the stage. A
  // card drawn before and after flies from where it was to where it lands. A card new to a local graph grows out of the
  // part that held it on the map, or out of the focus, and one leaving for the map shrinks into its part where the map
  // draws that. The rest of the old frame fades out as the new one fades in. With reduced motion the stage changes at
  // once, and a press, a wheel or a key on the stage, or going anywhere else, ends the move where it would have ended.
  var PULL_MS = 480, pull = null, layers = [partLayer, miniLayer, resultLayer, cardRouteLayer, linkLayer, backdropLayer, labelLayer];
  function carry(change) {
    endPull();
    if (reduceMotion || unpainted) { change(); return; }
    var from = drawnBoxes();
    pull = {collect: true, arriving: new Set(), ghosts: new Map(), cards: [], frame: 0};
    try { change(); } catch (error) { pull.collect = false; endPull(); throw error; }
    pull.collect = false;
    var to = drawnBoxes(), origin = state.local && from.cards.get(state.local.id);
    to.cards.forEach(function (box, id) {
      var start = from.cards.get(id) || state.local && dot(tileOf(id, from.parts) || origin);
      if (start) { fly(start, box, box); pull.arriving.add(id); }
    });
    var gone = new Set();
    from.cards.forEach(function (box, id) {
      var tile = !to.cards.has(id) && tileOf(id, to.parts);
      if (tile) { gone.add(id); fly(box, dot(tile), box); }
    });
    // The frame left keeps no copy of a card flying into its part, nor of its text.
    if (gone.size) pull.ghosts.forEach(function (node, key) {
      var kind = key.slice(0, key.indexOf(":")), rest = key.slice(kind.length + 1);
      var id = kind === "ct" ? rest.slice(0, rest.lastIndexOf(":")) : kind === "result" || kind === "cm" ? rest : null;
      if (id !== null && gone.has(id)) node.style.visibility = "hidden";
    });
    if (!pull.cards.length && !ghostLayer.firstChild && !mathGhost.firstChild) { endPull(); return; }
    pull.began = performance.now(); pull.stage = {w: size.w, h: size.h};
    render();
    stepPull();
  }
  // A plain card, of the class and corners of `card`, flying from `start` to `end` above the stage.
  function fly(start, end, card) {
    var node = flyLayer.appendChild(svg("g", {class: card.cls.replace(" pm-arriving", "")}));
    pull.cards.push({shape: node.appendChild(svg("rect", {rx: card.rx})), start: start, end: end});
  }
  function stepPull() {
    if (!pull) return;
    // A stage that changed shape under a move has moved its cards' places: they land at once.
    if (size.w !== pull.stage.w || size.h !== pull.stage.h) { endPull(); return; }
    var t = Math.min(1, (performance.now() - pull.began) / PULL_MS), e = t < 0.5 ? 4 * t * t * t : 1 - Math.pow(2 - 2 * t, 3) / 2;
    pull.cards.forEach(function (card) {
      var a = card.start, b = card.end;
      placeRect(card.shape, {x: a.x + (b.x - a.x) * e, y: a.y + (b.y - a.y) * e, w: a.w + (b.w - a.w) * e, h: a.h + (b.h - a.h) * e});
    });
    ghostLayer.style.opacity = mathGhost.style.opacity = String(1 - e);
    layers.concat(mathLayer).forEach(function (layer) { layer.style.opacity = String(e); });
    if (t < 1) pull.frame = requestAnimationFrame(stepPull); else endPull();
  }
  // A move still being set up, as when its change reaches the book and back, runs on.
  function endPull() {
    if (!pull || pull.collect) return;
    var landed = pull.arriving.size > 0;
    cancelAnimationFrame(pull.frame);
    pull = null;
    ghostLayer.textContent = flyLayer.textContent = mathGhost.textContent = "";
    ghostLayer.style.opacity = mathGhost.style.opacity = "";
    layers.concat(mathLayer).forEach(function (layer) { layer.style.opacity = ""; });
    if (landed) render();
  }
  ["pointerdown", "wheel", "keydown"].forEach(function (type) { stage.addEventListener(type, endPull, true); });
  // Every result card and part the frame drew, by id: its box on the stage, its class and its corner radius. A part
  // shown only as a faint tile inside a closed one counts, where it has no box of its own.
  function drawnBoxes() {
    var cards = new Map(), parts = new Map(), minis = new Map();
    keyed.forEach(function (node, key) {
      var kind = key.slice(0, key.indexOf(":")), shape = kind === "mini" ? node : node.firstChild;
      if (!shape || shape.tagName !== "rect") return;
      var box = {x: +shape.getAttribute("x"), y: +shape.getAttribute("y"), w: +shape.getAttribute("width"),
        h: +shape.getAttribute("height"), cls: node.getAttribute("class"), rx: shape.getAttribute("rx")};
      var id = key.slice(kind.length + 1);
      if (kind === "result") cards.set(id, box); else if (kind === "part") parts.set(id, box); else if (kind === "mini") minis.set(id, box);
    });
    minis.forEach(function (box, id) { if (!parts.has(id)) parts.set(id, box); });
    return {cards: cards, parts: parts};
  }
  // The deepest part holding result `id` that a frame drew, from search.json, which knows every part's chain.
  function tileOf(id, parts) {
    var row = model.search && model.search.rowOf.get(id);
    if (row === undefined) return null;
    var chain = partChainFromSearch(model.search.rows[row][2]);
    for (var i = chain.length - 1; i >= 0; i--) if (parts.has(chain[i])) return parts.get(chain[i]);
    return null;
  }
  function dot(box) { return box ? {x: box.x + box.w / 2 - 1, y: box.y + box.h / 2 - 1, w: 2, h: 2} : null; }
  // The whole graph fitted to the stage, or, where its cards would be too small to carry titles, as close as carries
  // them. There the focus, its direct uses and what it feeds into stay on the stage where they fit, and of the views
  // that keep them, the one that shows the most cards whole, the furthest right of equals, is centred on its cards.
  function localCamera() {
    var layout = state.local.layout, b = layout.bounds, k = Math.min(1.25, fitK(b, 0.94)), at = centerOf(b);
    var least = CARD_TEXT_W / LG.constants.CARD_W, v = state.local.view, focus = layout.boxes[v.focus];
    if (k >= least) return {x: at[0], y: at[1], k: k};
    var w = size.w / least, pad = 20 / least, boxes = Object.keys(layout.boxes).map(function (row) { return layout.boxes[row]; });
    var span = function (list) {
      return [Math.min.apply(null, list.map(function (box) { return box.x; })) - pad,
        Math.max.apply(null, list.map(function (box) { return box.x + box.w; })) + pad];
    };
    var near = span([v.focus].concat(v.feeds, v.nodes.filter(function (node) { return node.depth === 1; }).map(function (node) {
      return node.row; })).map(function (row) { return layout.boxes[row]; }));
    if (near[1] - near[0] > w) near = span([focus]);
    // Each view tried puts a card's edge at an edge of the stage, as far as the cards kept allow.
    var best = {shown: [focus], left: -Infinity};
    if (near[1] - w <= near[0]) boxes.forEach(function (box) {
      [box.x - pad, box.x + box.w + pad - w].forEach(function (left) {
        left = clamp(left, near[1] - w, near[0]);
        var shown = boxes.filter(function (other) { return other.x >= left && other.x + other.w <= left + w; });
        if (shown.length > best.shown.length || shown.length === best.shown.length && left > best.left) best = {shown: shown, left: left};
      });
    });
    var x = span(best.shown);
    return {x: (x[0] + x[1]) / 2, y: focus.y + focus.h / 2, k: least};
  }
  var LEVELS = {1: "Two steps back, and everything it uses directly", 2: "Three steps back, and two forward",
    3: "Everything it builds on, the nearest " + (LG ? LG.constants.CAP : "") + " at most, and three steps forward"};
  function localTitle(row) { return model.search.rows[row][0]; }
  // Arrowheads into one card keep this far apart, centre to centre, in pixels.
  var ARROW_GAP = 12;
  // At the smallest zoom that shows titles, the focus card holds its whole title and status line, with a line to spare
  // for a formula, whose typeset width its plain text only estimates, and the links at each side have their ends
  // ARROW_GAP apart.
  function localLayout(view) {
    var k = CARD_TEXT_W / LG.constants.CARD_W, into = 0, gap = ARROW_GAP / k, title = localTitle(view.focus);
    view.edges.concat(view.via).forEach(function (edge) { if (edge[0] === view.focus) into++; });
    var lines = wholeTitle(title, LG.constants.FOCUS_W * k).length + (hasMath(title) ? 1 : 0);
    var focusH = Math.max(cardTextHeight(lines, true) / k, L.sideFor(into, gap), L.sideFor(view.feeds.length, gap));
    var layout = LG.layout(view, focusH), routes = [];
    layout.leftOut = leftOut(view);
    view.edges.forEach(function (edge) { routes.push({key: localKey(layout, edge), from: String(edge[1]), to: String(edge[0]), rest: edge[0] === view.focus || edge[1] === view.focus}); });
    view.via.forEach(function (edge) { routes.push({key: "lv:" + edge[0] + ">" + edge[1], from: String(edge[1]), to: String(edge[0])}); });
    layout.routes = new Map(L.routeColumns(routes, layout.boxes).map(function (route) { return [route.key, route]; }));
    return layout;
  }
  // The focus's links that the map of its part leaves out, since other links there imply them, as "user>used" rows.
  // The local graph draws them faint under "li:" keys, so the focus's "lr:" links in its part are ones the map draws.
  function leftOut(view) {
    var out = new Set(), rows = model.search.rows, entry = model.results.get(rows[view.focus][3]);
    var record = entry && part(entry.home), implied = record && record.view ? record.view.impliedLinks : [];
    if (!implied.length) return out;
    var pairs = new Set(implied.map(function (edge) { return edge[0] + "\n" + edge[1]; }));
    view.edges.forEach(function (edge) {
      if ((edge[0] === view.focus || edge[1] === view.focus) && pairs.has(rows[edge[0]][3] + "\n" + rows[edge[1]][3])) out.add(edge[0] + ">" + edge[1]);
    });
    return out;
  }
  function localKey(layout, edge) { return (layout.leftOut.has(edge[0] + ">" + edge[1]) ? "li:" : "lr:") + edge[0] + ">" + edge[1]; }
  var LEFT_OUT = "; other links imply it, so the map leaves it out";
  // The level is named only where the panel offers levels.
  function localWords() {
    var v = state.local.view, adds = state.local.levels.adds;
    return "Local graph of " + plain(localTitle(v.focus)) + (adds[1] || adds[2] ? ", level " + v.level : "") + ". " + countWords(v);
  }
  // The chips count as shown: the panel lists them.
  function countWords(v) {
    return v.total ? "Showing " + num(v.nodes.length + v.chips.length) + " of " + num(v.total) + (v.total === 1 ? " result" : " results") +
      " it builds on" : "It builds on no other result.";
  }
  // The panel on the stage: the focus, the level stepper, how much is shown, the hubs drawn as chips (the most used
  // first), and the way back to the map.
  var CHIPS = 12;
  // The second press of a double-click lands on the panel the first one drew: it does nothing.
  localPanel.addEventListener("click", function (event) { if (event.detail > 1) event.stopPropagation(); }, true);
  function showLocalPanel() {
    var v = state.local.view, focused = localPanel.contains(document.activeElement) ? document.activeElement.dataset.level : null;
    var previous = localPanel.querySelector(".pm-local-details");
    var expanded = Boolean(previous) && previous.getAttribute("aria-expanded") === "true";
    localPanel.hidden = false;
    localPanel.setAttribute("aria-label", "What " + plain(localTitle(v.focus)) + " builds on");
    var heading = el("p", "pm-local-title");
    heading.append(el("span", "pm-kicker", "Builds on"), titled(el("strong"), localTitle(v.focus)));
    // A level that draws nothing more than the one below it is shown but cannot be chosen. Where no level adds
    // anything, as for a result that builds on nothing, there are no levels, and the count says why.
    var adds = state.local.levels.adds;
    var close = el("button", "pm-local-close", "\u2190 Map");
    close.type = "button"; close.title = "Back to the map (Escape)";
    close.setAttribute("aria-label", "Back to the map");
    close.addEventListener("click", function () { if (state.local) closeLocal(); });
    var tools = el("div", "pm-local-tools"); tools.append(close);
    if (adds[1] || adds[2]) {
      var levels = el("div", "pm-local-levels");
      levels.append(el("span", "", "Level"));
      [1, 2, 3].forEach(function (level) {
        var button = el("button", "", String(level));
        button.type = "button"; button.dataset.level = level;
        button.title = adds[level - 1] ? LEVELS[level] : "Shows nothing more than level " + (level - 1);
        button.setAttribute("aria-pressed", String(level === v.level));
        button.setAttribute("aria-label", "Level " + level + ": " + button.title);
        if (adds[level - 1]) button.addEventListener("click", function () { setLevel(level); });
        else button.setAttribute("aria-disabled", "true");
        levels.append(button);
      });
      tools.append(levels);
    }
    // Shown of all it builds on, in full on hover; a result that builds on nothing says so in words.
    var count = el("span", "pm-local-count", v.total ? num(v.nodes.length + v.chips.length) + " / " + num(v.total) : countWords(v));
    count.title = countWords(v);
    tools.append(count);
    // The title and the hubs it lists come on request, so the toolbar alone stands over the graph. A button, not a
    // <details>: in the book, Material draws a <details> as a note box.
    var details = el("button", "pm-local-details", "Details");
    details.type = "button"; details.setAttribute("aria-expanded", String(expanded));
    var extra = el("div", "pm-local-extra"); extra.hidden = !expanded;
    extra.append(heading);
    details.addEventListener("click", function () {
      extra.hidden = !extra.hidden;
      details.setAttribute("aria-expanded", String(!extra.hidden));
    });
    tools.append(details);
    var parts = [tools, extra];
    if (v.chips.length) {
      var chips = el("p", "pm-local-chips");
      chips.append(el("span", "", "Widely used, not drawn:"));
      var chip = function (row) {
        var button = el("button", "pm-hub"); button.type = "button";
        button.title = "Used by " + num(model.graph.indegree[row]) + " results";
        button.append(titled(el("span"), localTitle(row)));
        button.addEventListener("click", function () { openLocal(model.search.rows[row][3], state.local ? state.local.level : 1).catch(report); });
        return button;
      };
      chips.append.apply(chips, v.chips.slice(0, CHIPS).map(chip));
      // The rest on request, so every hub stays reachable; the row scrolls.
      if (v.chips.length > CHIPS) {
        var more = el("button", "pm-chips-more", "+" + num(v.chips.length - CHIPS) + " more"); more.type = "button";
        more.addEventListener("click", function () {
          var rest = v.chips.slice(CHIPS).map(chip);
          more.replaceWith.apply(more, rest);
          typesetHidden(chips);
          rest[0].focus();
        });
        chips.append(more);
      }
      extra.append(chips);
    }
    localPanel.replaceChildren.apply(localPanel, parts);
    typesetHidden(localPanel);
    var again = focused && localPanel.querySelector('[data-level="' + focused + '"]');
    if (again) again.focus();
  }
  // Drawn instead of the map while open: the focus, what it builds on to its left in columns by depth, and what it
  // feeds into to its right in a column for each step forward, as cards in the map's status colours. Arrows run from
  // what is used to what uses it, and a dotted "via n" edge stands for n results between that are not drawn. A link of
  // the focus that the map of its part leaves out, since other links imply it, is faint.
  var NO_STUBS = {stubs: {}};
  function drawLocal() {
    var local = state.local, v = local.view, text = LG.constants.CARD_W * camera.k >= CARD_TEXT_W, g = model.graph;
    var ahead = [].concat.apply([], v.ahead.map(function (column) { return column.rows; }));
    [v.focus].concat(v.nodes.map(function (node) { return node.row; }), v.feeds, ahead).forEach(function (row) {
      var search = model.search.rows[row];
      drawCard({row: {id: search[3], title: search[0], status: g.statuses[g.status[row]], caption: g.captions && g.captions[g.caption[row]]},
        box: local.layout.boxes[row]}, NO_STUBS, text, row === v.focus);
    });
    v.edges.forEach(function (edge) {
      var on = edge[0] === v.focus || edge[1] === v.focus, implied = local.layout.leftOut.has(edge[0] + ">" + edge[1]);
      localLink(localKey(local.layout, edge), edge, "pm-route pm-card-route" + (edge[2] ? " pm-proof" : "") + (on ? " pm-involved" : " pm-background-route") + (implied ? " pm-implied" : ""), on,
        plain(localTitle(edge[0])) + " uses " + plain(localTitle(edge[1])) + (edge[2] ? " in its proof" : "") + (implied ? LEFT_OUT : ""));
    });
    v.via.forEach(function (edge) {
      var off = edge[0] !== v.focus && edge[1] !== v.focus;
      var mid = localLink("lv:" + edge[0] + ">" + edge[1], edge, "pm-route pm-via" + (off ? " pm-background-route" : ""), false,
        plain(localTitle(edge[0])) + " uses " +
        plain(localTitle(edge[1])) + " through " + num(edge[2]) + (edge[2] === 1 ? " result" : " results") + " not drawn");
      if (mid) setText(keep(labelLayer, "lvt:" + edge[0] + ">" + edge[1], "text", {x: mid[0], y: mid[1] - 5, class: "pm-via-label"}), "via " + num(edge[2]));
    });
    local.layout.more.forEach(function (more, index) {
      var at = toScreen(more.x, more.y);
      setText(keep(labelLayer, "lmore:" + index, "text", {x: cx(at[0] + 10), y: cy(at[1]), class: "pm-card-meta"}), "+" + num(more.n) + " more");
    });
    drawPin(null);
    // The stage's hint says only what went wrong here.
    if (state.error && hint.textContent !== state.error) hint.textContent = state.error;
    hint.classList.toggle("pm-hint-strong", Boolean(state.error));
    hint.hidden = !state.error;
  }
  // Routes stay in gaps between cards; a "via" label uses the route's midpoint.
  function localLink(key, edge, cls, on, words) {
    var route = state.local.layout.routes.get(key);
    if (!route || !routeVisible(route.points)) return null;
    var path = keep(cardRouteLayer, key, "path", {
      d: routePath(route.points, route.radius),
      "data-from": model.search.rows[edge[1]][3], "data-to": model.search.rows[edge[0]][3],
      class: cls, "stroke-width": on ? 2 : 1.25, "marker-end": arrow(on)});
    setText(path.firstChild || path.appendChild(svg("title")), words);
    var lengths = [], total = 0, points = route.points;
    for (var i = 2; i < points.length; i += 2) { var length = Math.hypot(points[i] - points[i - 2], points[i + 1] - points[i - 1]); lengths.push(length); total += length; }
    var remaining = total / 2;
    for (i = 0; i < lengths.length; i++) {
      if (remaining <= lengths[i]) {
        var t = lengths[i] ? remaining / lengths[i] : 0, at = toScreen(points[2 * i] + t * (points[2 * i + 2] - points[2 * i]), points[2 * i + 1] + t * (points[2 * i + 3] - points[2 * i + 1]));
        return [cx(at[0]), cy(at[1])];
      }
      remaining -= lengths[i];
    }
    return null;
  }

  // ---------------------------------------------------------------- search
  function loadSearch() {
    if (model.search) return Promise.resolve(model.search);
    if (!model.searchLoading) {
      model.searchLoading = fetchJSON("search.json").then(function (data) {
        var partById = new Map(), byId = new Map(), rowOf = new Map();
        data.parts.forEach(function (row) { partById.set(row[0], row); });
        var rows = data.rows.map(function (row, index) {
          var id = typeof row[3] === "string" ? data.parts[row[2]][0] + "/" + row[3] : row[3][0];
          var entry = [row[0], row[1], row[2], id, String(row[0]).toLowerCase(), String(row[1]).toLowerCase()];
          byId.set(id, entry); rowOf.set(id, index);
          return entry;
        });
        // rowOf: each result's row, which relations.json is indexed by.
        model.search = {data: data, rows: rows, partById: partById, byId: byId, rowOf: rowOf};
        return model.search;
      });
    }
    return model.searchLoading;
  }
  var activeHit = -1, hitRows = [];
  function runSearch() {
    var query = search.value.trim().toLowerCase();
    if (!query) { hits.hidden = true; return; }
    if (!model.search) {
      hits.hidden = false; hits.replaceChildren(el("li", "pm-note", "Loading every theorem's name…"));
      loadSearch().then(runSearch, function () { hits.replaceChildren(el("li", "pm-note", "Search is unavailable.")); });
      return;
    }
    var scored = [];
    for (var i = 0; i < model.search.rows.length && scored.length < 4000; i++) {
      var row = model.search.rows[i], title = row[4], lean = row[5], rank = 0;
      if (title === query || lean === query) rank = 1;
      else if (title.indexOf(query) === 0 || lean.indexOf(query) === 0 || lean.endsWith("." + query)) rank = 2;
      else if (title.indexOf(query) > 0) rank = 3;
      else if (lean.indexOf(query) > 0) rank = 4;
      if (rank) scored.push([rank, row]);
    }
    scored.sort(function (a, b) { return a[0] - b[0] || a[1][0].length - b[1][0].length; });
    hitRows = scored.slice(0, 20).map(function (pair) { return pair[1]; });
    activeHit = hitRows.length ? 0 : -1;
    hits.replaceChildren();
    if (!hitRows.length) hits.append(el("li", "pm-note", tracked() ? "No theorem or Lean name matches." : "No theorem matches."));
    hitRows.forEach(function (row, index) {
      var item = el("li"), button = el("button", "pm-hit");
      button.type = "button"; button.setAttribute("role", "option"); button.setAttribute("aria-selected", String(index === activeHit));
      button.append(titled(el("span", "pm-hit-title"), row[0]));
      var meta = el("span", "pm-hit-meta"), chain = partChainFromSearch(row[2]);
      meta.append(document.createTextNode(chain.map(function (id) { return plain(model.search.partById.get(id)[1]); }).join(" / ")));
      if (row[1]) { meta.append(document.createTextNode(" · ")); meta.append(el("code", "", row[1])); }
      button.append(meta);
      button.addEventListener("click", function () { choose(row); });
      item.append(button); hits.append(item);
    });
    typesetHidden(hits);
    hits.hidden = false;
  }
  function choose(row) {
    hits.hidden = true;
    arrive(row[3], partChainFromSearch(row[2])).catch(report);
  }
  search.addEventListener("focus", function () { loadSearch().catch(function () {}); });
  search.addEventListener("input", runSearch);
  search.addEventListener("keydown", function (event) {
    if (event.key === "ArrowDown" || event.key === "ArrowUp") {
      if (!hitRows.length) return;
      event.preventDefault();
      activeHit = (activeHit + (event.key === "ArrowDown" ? 1 : hitRows.length - 1)) % hitRows.length;
      hits.querySelectorAll(".pm-hit").forEach(function (button, index) { button.setAttribute("aria-selected", String(index === activeHit)); });
    } else if (event.key === "Enter" && activeHit >= 0) {
      event.preventDefault(); choose(hitRows[activeHit]);
    } else if (event.key === "Escape") { hits.hidden = true; }
  });
  document.addEventListener("pointerdown", function (event) { if (!searchBox.contains(event.target)) hits.hidden = true; });

  // ---------------------------------------------------------------- side panel and reading pane
  // A project that tracks no Lean has no progress to draw: the empty string appends nothing visible.
  function bar(status) {
    if (!tracked()) return "";
    var counts = mix(status), total = counts.done + counts.progress + counts.planned || 1, node = el("div", "pm-bar");
    ["done", "progress", "planned"].forEach(function (kind) {
      var span = el("span"); span.style.width = (100 * counts[kind] / total) + "%"; span.style.background = color(kind); node.append(span);
    });
    node.setAttribute("aria-label", num(counts.done) + " finished, " + num(counts.progress) + " in progress, " + num(counts.planned) + " planned");
    node.setAttribute("role", "img");
    return node;
  }
  function renderSide() {
    var index = model.index, active = document.activeElement, focused = active && sideInner.contains(active) ? active.dataset.part : null;
    var scroll = side.scrollTop;
    sideInner.replaceChildren();
    sideInner.append(el("h1", "pm-project", plain(index.title)));
    var stats = el("div", "pm-stats"), counts = mix(index.status);
    [[num(index.results), "results"], [num(index.regions.length), index.regions.length === 1 ? "section" : "sections"]].concat(tracked() ? [[num(counts.done), "finished"]] : []).forEach(function (pair) {
      var stat = el("div", "pm-stat"); stat.append(el("strong", "", pair[0]), el("span", "", pair[1])); stats.append(stat);
    });
    sideInner.append(stats, bar(index.status));
    if (tracked()) {
      var legend = el("div", "pm-legend");
      [["done", "finished"], ["progress", "in progress"], ["planned", "planned"]].forEach(function (pair) {
        var item = el("span"), swatch = el("i"); swatch.style.background = color(pair[0]); item.append(swatch, document.createTextNode(pair[1])); legend.append(item);
      });
      sideInner.append(legend);
    }
    // The links the map draws: a picked part's arrows to its neighbours, the routes between a part's parts, and those
    // between its results.
    var key = el("div", "pm-edge-key");
    [["pm-key-link", 2.5, "a picked part, to what uses it"], ["pm-route pm-part-route", 2, "the parts a part uses most, to it"],
      ["pm-route", 1.25, "a result, to what uses it"], ["pm-route pm-proof", 1.25, "used only in proofs"],
      ["pm-route pm-involved pm-implied", 1.25, "implied by other links"]].forEach(function (row) {
      var item = el("span"), sample = svg("svg", {width: 30, height: 10, "aria-hidden": "true"});
      sample.appendChild(svg("path", {d: "M2,5H24", class: row[0], "stroke-width": row[1], "marker-end": arrow(row[0] === "pm-key-link" || row[0].indexOf("pm-involved") >= 0)}));
      item.append(sample, document.createTextNode(row[2])); key.append(item);
    });
    sideInner.append(key);
    var outline = el("ul", "pm-outline");
    index.regions.forEach(function (summary) {
      var item = el("li"), button = el("button");
      button.type = "button"; button.dataset.part = summary.id;
      button.append(el("span", "", plain(summary.title)), el("span", "pm-count", num(summary.results)));
      button.addEventListener("click", function () { showInContext(summary.id).catch(report); });
      item.append(button);
      var record = part(summary.id);
      if (record && record.data && record.kids.length) {
        var sub = el("ul");
        record.kids.slice(0, 40).forEach(function (id) {
          var child = part(id), li = el("li"), b = el("button");
          b.type = "button"; b.dataset.part = id;
          b.append(el("span", "", plain(child.summary.title)), el("span", "pm-count", num(child.summary.results)));
          b.addEventListener("click", function () { showInContext(id).catch(report); });
          li.append(b); sub.append(li);
        });
        item.append(sub);
      }
      outline.append(item);
    });
    sideInner.append(outline);
    if (index.facets && index.facets.length) {
      var facets = el("fieldset", "pm-facets");
      facets.append(el("legend", "", "Show results from"));
      index.facets.forEach(function (name) {
        var label = el("label"), box = el("input"); box.type = "checkbox"; box.checked = !state.facets || state.facets.has(name);
        box.addEventListener("change", function () {
          var checked = new Set(Array.from(facets.querySelectorAll("input")).filter(function (b) { return b.checked; }).map(function (b) { return b.value; }));
          state.facets = checked.size === index.facets.length ? null : checked;
          schedule(); rememberCamera();
        });
        box.value = name; label.append(box, document.createTextNode(" " + name)); facets.append(label);
      });
      sideInner.append(facets);
    }
    side.scrollTop = scroll;
    var again = focused && Array.from(sideInner.querySelectorAll("button")).find(function (button) { return button.dataset.part === focused; });
    if (again) again.focus();
  }
  // The outline lists each region's parts once they arrive.
  var outlineTimer = 0;
  function outlineSoon() { clearTimeout(outlineTimer); outlineTimer = setTimeout(renderSide, 400); }
  var shownPart = null;
  function pathLine(chain) {
    var line = el("p", "pm-path");
    chain.forEach(function (id, index) {
      if (index) line.append(document.createTextNode(" / "));
      var button = el("button", "", plain(part(id) ? part(id).summary.title : id)); button.type = "button";
      button.addEventListener("click", function () { leaveFor(id).catch(report); });
      line.append(button);
    });
    return line;
  }
  function showPart(record) {
    if (!record || state.selected || shownPart === record.id) return;
    shownPart = record.id;
    reader.scrollTop = 0;
    // Parts its rows name may have loaded since it was built.
    if (record.titles) titleOwn(record);
    var links = record.id !== ROOT && record.data && record.data.links;
    state.links = links ? new Map() : null;
    if (links) {
      links.uses.forEach(function (row) { state.links.set(row[0], "uses"); });
      links.used_by.forEach(function (row) { state.links.set(row[0], state.links.has(row[0]) ? "both" : "used-by"); });
    }
    schedule();
    readerInner.replaceChildren();
    if (record.id === ROOT) {
      var index = model.index;
      readerInner.append(el("p", "pm-kicker", "Whole project"), el("h2", "", plain(index.title)));
      readerInner.append(sizeLine(index, num(index.results) + " results in " + num(index.regions.length) + (index.regions.length === 1 ? " section." : " sections.")), bar(index.status));
      var flows = (index.region_edges || []).slice().sort(function (a, b) { return b[2] + b[3] - a[2] - a[3]; });
      if (flows.length) {
        readerInner.append(el("h3", "", "How the sections build on each other"));
        readerInner.append(paged(flows, 8, function (edge) {
          var li = el("li", "pm-flow"), user = part(edge[0]), used = part(edge[1]);
          li.append(el("span", "", plain(user ? user.summary.title : edge[0]) + " uses " + plain(used ? used.summary.title : edge[1])),
            el("small", "", num(edge[2] + edge[3]) + (edge[2] + edge[3] === 1 ? " link" : " links")));
          return li;
        }));
      }
      return;
    }
    var summary = record.summary;
    readerInner.append(el("p", "pm-kicker", "Part"), el("h2", "", plain(summary.title)));
    readerInner.append(pathLine(chainOf(record.id).slice(0, -1)));
    readerInner.append(sizeLine(summary, num(summary.results) + " results" + (summary.parts ? " in " + num(summary.parts) + " parts" : "") + "."), bar(summary.status));
    if (links) {
      var most = Math.max.apply(null, links.uses.concat(links.used_by).map(function (row) { return row[3]; }).concat([1]));
      var home = part(record.parent) && record.parent !== ROOT ? part(record.parent).summary.title : null;
      readerInner.append(linkList("Builds on", "uses", links.uses, links.uses_total, most, home, function (row) {
        return "Uses " + num(row[3]) + (row[3] === 1 ? " result" : " results") + " in " + plain(row[1]);
      }));
      readerInner.append(linkList("Used by", "used-by", links.used_by, links.used_by_total, most, home, function (row) {
        return num(row[3]) + (row[3] === 1 ? " result" : " results") + " in " + plain(row[1]) + (row[3] === 1 ? " uses it" : " use it");
      }));
      if (links.uses.length || links.used_by.length) readerInner.append(el("p", "pm-empty pm-link-note", "On the map, the parts in view are outlined, and while this part is picked with one click, or opened with a second, arrows run to them with dots flowing from what is used to what uses it. Bars count the results involved."));
    }
    if (record.kids.length) { readerInner.append(el("h3", "", "Parts (" + num(record.kids.length) + ")")); readerInner.append(listOfParts(record.kids)); }
    if (summary.api && summary.api.length) {
      // Single results come last, folded: the parts above say more about how this one fits.
      var more = el("details", "pm-more"), list = el("ul", "pm-list");
      more.append(el("summary", "", "Most-used results (" + num(summary.api_total) + ")"));
      summary.api.forEach(function (row) {
        var item = el("li"), button = el("button"); button.type = "button";
        button.append(titled(el("span"), row[1]), el("small", "", "used " + num(row[2]) + (row[2] === 1 ? " time" : " times")));
        button.addEventListener("click", function () { arriveById(row[0]).catch(report); });
        item.append(button); list.append(item);
      });
      more.append(list);
      if (summary.api_total > summary.api.length) more.append(el("p", "pm-empty", "The " + num(summary.api.length) + " most used are listed."));
      readerInner.append(more);
      typesetHidden(list);
    }
  }
  // Neighbouring parts for the panel, biggest first, each with a bar for how many results the link involves.
  function linkList(heading, role, rows, total, most, home, describe) {
    var section = el("section", "pm-links pm-" + role), title = el("h3");
    title.append(document.createTextNode(heading + (total ? " · " + num(total) + (total === 1 ? " part" : " parts") : "")));
    section.append(title);
    if (!rows.length) { section.append(el("p", "pm-empty", role === "uses" ? "Nothing outside it." : "Nothing outside uses it.")); return section; }
    var list = el("ul", "pm-list pm-link-list");
    rows.forEach(function (row) {
      var item = el("li"), button = el("button"), name = el("span", "pm-link-name"), meter = el("span", "pm-meter"), fill = el("i");
      button.type = "button"; button.title = describe(row);
      name.append(el("span", "", plain(row[1])));
      // Where a neighbour sits, when that is not beside this part.
      if (row[2] && row[2] !== home) name.append(el("small", "", plain(row[2])));
      fill.style.width = Math.max(4, Math.round(100 * row[3] / most)) + "%"; meter.append(fill);
      button.append(name, meter, el("small", "", num(row[3])));
      button.addEventListener("click", function () { state.linkHover = null; showInContext(row[0]).catch(report); });
      button.addEventListener("mouseenter", function () { state.linkHover = row[0]; schedule(); });
      button.addEventListener("mouseleave", function () { state.linkHover = null; schedule(); });
      item.append(button); list.append(item);
    });
    section.append(list);
    if (total > rows.length) section.append(el("p", "pm-empty", "The " + num(rows.length) + " with the most links are listed."));
    return section;
  }
  function listOfParts(ids) {
    return paged(ids.filter(part), 60, function (id) {
      var record = part(id), item = el("li"), button = el("button"); button.type = "button";
      button.append(el("span", "", plain(record.summary.title)), el("small", "", num(record.summary.results)));
      button.addEventListener("click", function () { showInContext(id).catch(report); });
      item.append(button);
      return item;
    });
  }
  // A list that shows its first items and pages through the rest, so every entry stays reachable.
  function paged(items, step, render) {
    var box = el("div", "pm-paged"), list = el("ul", "pm-list"), more = el("button", "pm-show-more"), shown = 0;
    more.type = "button";
    function page() {
      items.slice(shown, shown + step).forEach(function (item) { list.append(render(item)); });
      shown = Math.min(items.length, shown + step);
      more.textContent = "Show more (" + num(items.length - shown) + " left)";
      more.hidden = shown >= items.length;
      typesetHidden(list);
    }
    more.addEventListener("click", page);
    page();
    box.append(list, more);
    return box;
  }
  // Formulas go to the site's MathJax runtime (javascripts/mathjax.js), which reads only the spans marked for it.
  function typeset(node) {
    return Promise.resolve(window.AutoformMath && typeof window.AutoformMath.refresh === "function" ? window.AutoformMath.refresh(node) : null);
  }
  // The explorer's reading of a summary: closed code spans and unambiguous inline formulas; anything else stays literal.
  var MARKUP = /\\([\\`$])|(?<![\\`])(`+)(?!`)([^\n]*?)(?<!`)\2(?!`)|(?<![\\$])\$(?![\s$])((?:\\.|[^\\$\n])+?)(?<!\s)\$(?![$\d])|(?<!\\)\\\(((?:\\[^)]|[^\\\n])+?)\\\)/g;
  function withMath(node, text) {
    text = String(text || "");
    var last = 0, match, parts = [];
    MARKUP.lastIndex = 0;
    while ((match = MARKUP.exec(text))) {
      // An unmatched backtick may own later dollars: keep the whole text literal instead of guessing where code ends.
      if (text.slice(last, match.index).indexOf("`") >= 0) { node.append(document.createTextNode(text)); return node; }
      if (match.index > last) parts.push(document.createTextNode(text.slice(last, match.index)));
      parts.push(match[1] !== undefined ? document.createTextNode(match[1]) : match[2] !== undefined ? el("code", "", match[3].trim()) :
        el("span", "arithmatex", "\\(" + (match[4] !== undefined ? match[4] : match[5]) + "\\)"));
      last = MARKUP.lastIndex;
    }
    if (text.slice(last).indexOf("`") >= 0) { node.append(document.createTextNode(text)); return node; }
    if (last < text.length) parts.push(document.createTextNode(text.slice(last)));
    parts.forEach(function (piece) { node.append(piece); });
    return node;
  }
  function statement(text, title) {
    text = String(text || "");
    // Summaries open with the title as their first sentence; the heading already says it.
    if (title && text.indexOf(title) === 0 && /^[.:]\s/.test(text.slice(title.length))) text = text.slice(title.length + 1).trim();
    return withMath(el("p", "pm-statement"), text);
  }
  // A link from published data: http(s) only, no credentials; anything else is dropped.
  function safeLink(value, base) {
    if (typeof value !== "string" || !value || /[\u0000-\u001f\u007f]/.test(value)) return null;
    try { var url = new URL(value, base); return /^https?:$/.test(url.protocol) && !url.username && !url.password ? url.href : null; }
    catch (_error) { return null; }
  }
  // The book's page for a result holds its complete statement, proof and sources; the reading pane shows that block
  // instead of the index's summary. The last PAGES pages stay parsed.
  var pages = new Map(), PAGES = 6, shownResult = 0;
  function pageAt(url) {
    var key = url.split("#")[0];
    if (!pages.has(key)) {
      if (pages.size >= PAGES) pages.delete(pages.keys().next().value);
      pages.set(key, request(key, "the result's page", function (response) { return response.text(); })
        .then(function (text) { return new DOMParser().parseFromString(text, "text/html"); })
        .catch(function (error) { pages.delete(key); throw error; }));
    }
    return pages.get(key);
  }
  // The result's block, cleaned as the explorer cleans what it borrows: no scripts or embeds, no handlers or inline
  // styles, links rebased to the page and kept only when safe, and no ids to clash with this page's. Its heading and
  // dependency list go, since the pane has its own.
  function borrowed(page, id, base) {
    var block = Array.from(page.querySelectorAll(".bp-thmwrapper")).find(function (node) { return node.getAttribute("data-autoform-node-id") === id; });
    if (!block) return null;
    var copy = document.importNode(block, true), source = copy.querySelector(".bp-code-link");
    source = source && safeLink(source.getAttribute("href"), base);
    copy.querySelectorAll(".bp-thmheading, .bp-dependencies, script, iframe, object, embed, base, link, style, form").forEach(function (node) { node.remove(); });
    [copy].concat(Array.from(copy.querySelectorAll("*"))).forEach(function (node) {
      Array.from(node.attributes).forEach(function (attribute) {
        var name = attribute.name.toLowerCase();
        if (/^on/.test(name) || name === "srcdoc" || name === "style" || name === "id") node.removeAttribute(attribute.name);
      });
      ["href", "src"].forEach(function (name) {
        var value = node.getAttribute(name);
        if (value == null) return;
        var safe = safeLink(value, base);
        if (safe) node.setAttribute(name, safe); else node.removeAttribute(name);
      });
    });
    return {block: copy, source: source};
  }
  // Settles once the shown result's statement from its book page and its formulas are in the reading pane.
  var readerReady = Promise.resolve();
  function showResult(id) {
    var entry = model.results.get(id);
    if (!entry) return;
    shownPart = null;
    reader.scrollTop = 0;
    var row = entry.row, rel = relationsOf(id), shown = ++shownResult;
    readerInner.replaceChildren();
    readerInner.append(el("p", "pm-kicker", row.caption || "Result"));
    readerInner.append(withMath(el("h2"), row.title));
    readerInner.append(pathLine(chainOf(entry.home)));
    var chip = [tracked() ? statusWords(row.status) : "", row.facet].filter(Boolean).join(" · ");
    if (chip) readerInner.append(el("span", "pm-chip", chip));
    var summary = row.summary ? statement(row.summary, row.title) : null;
    if (summary) readerInner.append(summary);
    var lean = el("div", "pm-lean");
    if (row.lean) { lean.append(el("code", "", row.lean)); readerInner.append(lean); }
    var actions = el("div", "pm-actions"), page = row.route && safeLink(row.route, routeBase);
    if (page) { var read = el("a", "", "Open in the book"); read.href = page; actions.append(read); }
    readerInner.append(actions);
    var book = page && window.DOMParser ? pageAt(page).then(function (parsed) {
      var math = shown === shownResult && state.selected === id && borrowed(parsed, id, page);
      if (!math) return;
      var holder = el("div", "pm-math"); holder.append(math.block);
      if (summary) summary.replaceWith(holder); else (lean.parentNode ? lean : actions).before(holder);
      if (math.source && row.lean) { var link = el("a", "", "Lean source"); link.href = math.source; lean.append(link); }
      return typeset(holder);
    }).catch(function () { /* the summary and the link to the book stay */ }) : null;
    // The informal lists come after the counted ones, and only when they hold a link, as the book's rows do.
    [["Uses", rel.uses], ["Used by", rel.usedBy], ["Informally uses", rel.informalUses], ["Informally used by", rel.informalUsedBy]].forEach(function (pair) {
      var informal = pair[0].indexOf("Informally") === 0;
      if (informal && !pair[1].length) return;
      readerInner.append(el("h3", "", pair[0] + " (" + num(pair[1].length) + ")"));
      if (!pair[1].length) { readerInner.append(el("p", "pm-empty", pair[0] === "Uses" ? "No prerequisites recorded." : "Nothing uses it yet.")); return; }
      if (informal) readerInner.append(el("p", "pm-empty", pair[0] === "Informally uses"
        ? "What the source's argument cites; status does not count these."
        : "What cites it in its source's argument; status does not count these."));
      readerInner.append(paged(pair[1], 12, function (item) {
        var other = model.results.get(item.id), outside = rel.outside.get(item.id);
        var titleText = other ? other.row.title : outside ? outside[1] : item.id;
        var where = other ? part(other.home).summary.title : outside && outside[2].length ? (part(outside[2][outside[2].length - 1]) || {summary: {title: ""}}).summary.title || "" : "";
        var li = el("li"), button = el("button"); button.type = "button";
        button.append(titled(el("span"), titleText), el("small", "", plain(where) + (item.informal || item.statement ? "" : " · proof")));
        button.addEventListener("click", function () { arriveById(item.id).catch(report); });
        li.append(button);
        return li;
      }));
    });
    readerReady = Promise.all([book, typeset(readerInner)]);
  }

  // ---------------------------------------------------------------- trail
  function updateTrail() {
    var here = currentPart();
    var chain = state.selected && model.results.get(state.selected) ? chainOf(model.results.get(state.selected).home)
      : here && here.id !== ROOT ? chainOf(here.id) : [];
    var signature = chain.join("|") + "#" + (state.selected || "");
    if (trail.dataset.signature === signature) return;
    trail.dataset.signature = signature;
    trail.replaceChildren();
    function step(text, go, current) {
      var item = el("li"), node = current ? el("span", "", text) : el("button", "", text);
      if (current) item.setAttribute("aria-current", "location");
      else { node.type = "button"; node.title = text; node.addEventListener("click", go); }
      item.append(node); trail.append(item);
    }
    step(plain(model.index.title), wholeProject, !chain.length && !state.selected);
    chain.forEach(function (id, index) {
      step(plain(part(id).summary.title), function () { leaveFor(id).catch(report); }, index === chain.length - 1 && !state.selected);
    });
    if (state.selected) step(plain(model.results.get(state.selected).row.title), null, true);
  }

  // ---------------------------------------------------------------- history
  // Where the camera is, or where it is going during a flight: history never records a pose halfway along one.
  function settled() { var at = flight ? flight.target : camera; return {x: at.x, y: at.y, k: at.k}; }
  function snapshot() {
    return {pm: 1, camera: settled(), selected: state.selected, focusPart: state.focusPart, picked: state.picked,
      chain: state.selected && model.results.get(state.selected) ? chainOf(model.results.get(state.selected).home) :
        state.focusPart && state.focusPart !== ROOT ? chainOf(state.focusPart) : [],
      local: state.local ? {id: state.local.id, level: state.local.level, before: state.local.before} : null};
  }
  // What Back restores besides the camera and the selection.
  function viewState() {
    return {query: search.value, facets: state.facets ? Array.from(state.facets) : null, readerScroll: reader.scrollTop, sideScroll: side.scrollTop};
  }
  // `leaving` is the view state of the entry being left, when the reading pane has already changed under it.
  function remember(replace, leaving) {
    if (embedded) return;
    var snap = snapshot();
    var hash = snap.selected ? "#result=" + encodeURIComponent(snap.selected) :
      snap.focusPart && snap.focusPart !== ROOT ? "#part=" + encodeURIComponent(snap.focusPart) : location.pathname + location.search;
    // The current entry keeps its camera, so Back returns to exactly where the reader was. A local graph's entry just
    // left has the graph's already: the camera is the map's again.
    var left = history.state && history.state.local && !state.local;
    try { history.replaceState(Object.assign({}, history.state || {}, {pm: 1, camera: left ? history.state.camera : settled(), selected: history.state && history.state.selected, focusPart: history.state && history.state.focusPart, chain: history.state && history.state.chain}, leaving || viewState()), ""); } catch (_e) { /* ignore */ }
    // Going nowhere new (Whole project from the whole project, Escape with nothing chosen) is not a new entry.
    var current = history.state, same = current && current.pm && current.selected === snap.selected &&
      current.focusPart === snap.focusPart && current.picked === snap.picked && sameLocal(current.local, snap.local);
    if (replace || same) history.replaceState(Object.assign(snap, viewState()), "", hash); else history.pushState(snap, "", hash);
  }
  function sameLocal(a, b) { return a ? Boolean(b) && a.id === b.id && a.level === b.level : !b; }
  window.addEventListener("popstate", function (event) {
    if (embedded) return;
    var snap = event.state;
    clearTimeout(cameraTimer);  // a camera write still pending belongs to the entry just left
    if (snap && snap.pm && snap.local) {
      search.value = snap.query || "";
      openLocal(snap.local.id, snap.local.level, {history: false, camera: snap.camera, before: snap.local.before}).catch(report);
      return;
    }
    var epoch = navigation();
    leaveLocal();
    if (!snap || !snap.pm) { state.picked = null; select(null, {history: false}); state.focusPart = ROOT; fitProject(true); live.textContent = "Whole project"; return; }
    ensureChain(snap.chain || []).then(function () {
      if (epoch !== navEpoch) return;
      state.focusPart = snap.focusPart || null;
      state.picked = snap.picked && part(snap.picked) ? snap.picked : null;
      search.value = snap.query || "";
      var facets = snap.facets ? new Set(snap.facets) : null;
      if (String(facets && Array.from(facets)) !== String(state.facets && Array.from(state.facets))) { state.facets = facets; renderSide(); }
      select(snap.selected || null, {history: false});
      side.scrollTop = snap.sideScroll || 0;
      // The reading pane may change again as the view arrives, and a result's statement and formulas land after it
      // opens. Its scroll comes back once both have, or a shorter pane would cut it short.
      var scrolled = function () {
        var restore = function () { if (epoch === navEpoch) reader.scrollTop = snap.readerScroll || 0; };
        readerReady.then(restore, restore);
      };
      var here = snap.selected && model.results.get(snap.selected);
      live.textContent = here ? "Showing " + plain(here.row.title) : state.focusPart && state.focusPart !== ROOT && part(state.focusPart) ?
        "Showing " + plain(part(state.focusPart).summary.title) : "Whole project";
      if (snap.camera) flyTo(snap.camera, scrolled); else scrolled();
    }).catch(report);
  });
  // Keep the camera of the current entry up to date as the reader moves around.
  var cameraTimer = 0;
  function rememberCamera() {
    if (embedded) return;
    clearTimeout(cameraTimer);
    cameraTimer = setTimeout(function () {
      var current = history.state && history.state.pm ? history.state : snapshot();
      try { history.replaceState(Object.assign({}, current, {camera: settled(), focusPart: state.focusPart}, viewState()), ""); } catch (_e) { /* ignore */ }
    }, 250);
  }
  reader.addEventListener("scroll", rememberCamera);
  side.addEventListener("scroll", rememberCamera);

  // ---------------------------------------------------------------- input
  var drag = null;
  // Zoom per pixel of Control scroll or pinch: a wheel notch (100 px) zooms 2.2 times and a full trackpad pinch about
  // 5, so a reader crosses the library's levels in a few gestures. A key or button press zooms twice.
  var ZOOM_PER_PIXEL = 0.008, ZOOM_STEP = 2;
  // As in the explorer: scrolling (a two-finger swipe) pans, and Control or Command with scroll zooms. Browsers send a
  // trackpad pinch as a Control scroll.
  canvas.addEventListener("wheel", function (event) {
    event.preventDefault();
    var box = canvas.getBoundingClientRect(), pixels = event.deltaMode === 1 ? 25 : 1;
    release();
    if (event.ctrlKey || event.metaKey) {
      zoomAt(clamp(Math.exp(-event.deltaY * pixels * ZOOM_PER_PIXEL), 0.25, 4), event.clientX - box.left, event.clientY - box.top);
    } else {
      camera = {x: camera.x + event.deltaX * pixels / camera.k, y: camera.y + event.deltaY * pixels / camera.k, k: camera.k};
      schedule();
    }
    rememberCamera();
  }, {passive: false});
  // A second finger turns a drag into a pinch, which zooms about the fingers' midpoint and pans with it; nothing is
  // activated when the fingers lift.
  var touches = new Map(), pinch = null;
  function spread() {
    var p = Array.from(touches.values()), box = canvas.getBoundingClientRect();
    return {d: Math.max(1, Math.hypot(p[0][0] - p[1][0], p[0][1] - p[1][1])), x: (p[0][0] + p[1][0]) / 2 - box.left, y: (p[0][1] + p[1][1]) / 2 - box.top};
  }
  function lift(event) {
    touches.delete(event.pointerId);
    if (pinch && touches.size < 2) { pinch = null; rememberCamera(); }
  }
  // The browser's count of quick presses in one place, from the mousedown that follows a pointerdown.
  var presses = 0;
  canvas.addEventListener("mousedown", function (event) { presses = event.detail; });
  canvas.addEventListener("pointerdown", function (event) {
    presses = 0;
    if (event.button !== 0) return;
    if (event.pointerType === "touch") touches.set(event.pointerId, [event.clientX, event.clientY]);
    if (touches.size === 2) { drag = null; canvas.classList.remove("pm-dragging"); release(); pinch = spread(); return; }
    if (touches.size > 2) return;
    drag = {x: event.clientX, y: event.clientY, cx: camera.x, cy: camera.y, moved: false, id: event.pointerId};
  });
  canvas.addEventListener("pointermove", function (event) {
    if (touches.has(event.pointerId)) touches.set(event.pointerId, [event.clientX, event.clientY]);
    if (pinch) {
      var now = spread();
      camera = {x: camera.x - (now.x - pinch.x) / camera.k, y: camera.y - (now.y - pinch.y) / camera.k, k: camera.k};
      zoomAt(now.d / pinch.d, now.x, now.y);
      pinch = now;
      return;
    }
    if (!drag || event.pointerId !== drag.id) return;
    // A press released off the map sent no pointerup here, so the drag ends at the next move with no button down.
    if (!event.buttons) { drag = null; canvas.classList.remove("pm-dragging"); return; }
    var dx = event.clientX - drag.x, dy = event.clientY - drag.y;
    if (!drag.moved && Math.hypot(dx, dy) < 4) return;
    if (!drag.moved) { drag.moved = true; canvas.setPointerCapture(drag.id); canvas.classList.add("pm-dragging"); release(); }
    camera = {x: drag.cx - dx / camera.k, y: drag.cy - dy / camera.k, k: camera.k};
    schedule();
  });
  function endDrag(event) {
    lift(event);
    if (!drag || event.pointerId !== drag.id) return;
    var moved = drag.moved; drag = null; canvas.classList.remove("pm-dragging");
    if (moved) { rememberCamera(); return; }
    // The second press of a double-click lands on the graph the first one drew, on another card: it opens nothing.
    if (presses > 1 && state.local) return;
    activate(event.target);
  }
  canvas.addEventListener("pointerup", endDrag);
  canvas.addEventListener("pointercancel", function (event) { lift(event); drag = null; canvas.classList.remove("pm-dragging"); });
  function activate(target) {
    var resultNode = target.closest && target.closest("[data-result]");
    if (resultNode) {
      var result = resultNode.getAttribute("data-result");
      if (state.local && state.local.id === result) return;
      // Without the relations file the click still selects the result, as it did before local graphs.
      var opening = openLocal(result, state.local ? state.local.level : 1), epoch = navEpoch;
      opening.catch(function (error) {
        if (epoch !== navEpoch) return;
        if (!state.local) { navigation(); select(result); }
        report(error);
      });
      return;
    }
    // A click between the local graph's cards keeps it open.
    if (state.local) return;
    var partNode = target.closest && target.closest("[data-part]");
    if (partNode) {
      var id = partNode.getAttribute("data-part"), inside = state.focusPart === id || state.focusPart + "#results" === id;
      if (state.picked === id) flyToPart(id, {open: true}).catch(report); else pick(id).catch(report);
      // A click in the part the view is already in, between its cards or its own results' cards, leaves the reader on
      // its page.
      if (!inside) tell(id);
      return;
    }
    if (state.selected) select(null); else unpick();
  }
  canvas.addEventListener("keydown", function (event) {
    // With a modifier the keys are the browser's: Command-Left goes Back, Command-0 resets its zoom.
    if (event.altKey || event.metaKey || event.ctrlKey) return;
    var target = event.target, step = 80;
    if (event.key === "Enter" || event.key === " ") {
      if (target !== canvas) { event.preventDefault(); activate(target); }
      return;
    }
    if (target !== canvas && !/^Arrow/.test(event.key) && "+-=0".indexOf(event.key) < 0 && event.key !== "Escape") return;
    if (event.key === "ArrowLeft") camera.x -= step / camera.k;
    else if (event.key === "ArrowRight") camera.x += step / camera.k;
    else if (event.key === "ArrowUp") camera.y -= step / camera.k;
    else if (event.key === "ArrowDown") camera.y += step / camera.k;
    else if (event.key === "+" || event.key === "=") zoomAt(ZOOM_STEP, size.w / 2, size.h / 2);
    else if (event.key === "-") zoomAt(1 / ZOOM_STEP, size.w / 2, size.h / 2);
    else if (event.key === "0") wholeProject();
    else if (event.key === "Escape") escape();
    else return;
    if (event.key !== "0" && event.key !== "Escape") release();
    event.preventDefault(); schedule();
    if (event.key !== "0") rememberCamera();
  });
  zoomIn.addEventListener("click", function () { release(); zoomAt(ZOOM_STEP, size.w / 2, size.h / 2); rememberCamera(); });
  zoomOut.addEventListener("click", function () { release(); zoomAt(1 / ZOOM_STEP, size.w / 2, size.h / 2); rememberCamera(); });
  function wholeProject() {
    var leaving = viewState();
    navigation(); leaveLocal(); state.focusPart = ROOT; state.picked = null; select(null, {history: false}); remember(false, leaving); fitProject(); live.textContent = "Whole project";
  }
  fitAll.addEventListener("click", wholeProject);
  // One level up from where the reader is: from a result to its part, from a part to the part around it.
  function upOneLevel() {
    if (state.local) { closeLocal(); return; }
    if (state.selected) {
      var home = model.results.get(state.selected) && model.results.get(state.selected).home;
      if (home) { tell(home); leaveFor(home).catch(report); } else select(null, {history: false});
      return;
    }
    var here = state.focusPart && state.focusPart !== ROOT && part(state.focusPart) || viewPart();
    if (!here || here.id === ROOT) return;
    // Embedded, the reader turns to the part the view is in before the view leaves it, as Up from a result does.
    if (embedded && fromBook !== here.id && hasPage(here.id)) { tell(here.id); return; }
    if (here.parent === ROOT || !part(here.parent)) wholeProject(); else { tell(here.parent); flyToPart(here.parent).catch(report); }
  }
  // Escape closes a local graph first, then lets go of what is chosen, then goes up a level.
  function escape() {
    if (state.local) return closeLocal();
    navigation();  // an opening still loading gives way too
    if (state.selected) select(null); else if (state.picked) unpick(); else upOneLevel();
  }
  upLevel.addEventListener("click", function () { unpick(); upOneLevel(); });
  document.addEventListener("keydown", function (event) {
    var active = document.activeElement, typing = !!active && /^(INPUT|TEXTAREA|SELECT)$/.test(active.tagName);
    // Embedded, "/" is the book's search, and the map's host handles its own Escape.
    if (embedded) return;
    if (event.key === "/" && active !== search && !typing) {
      event.preventDefault(); search.focus(); search.select();
    } else if (event.key === "Escape" && !typing && !event.defaultPrevented) { event.preventDefault(); escape(); }
  });
  // The world is packed for the stage's shape: a resize refits the camera, and turning between portrait and landscape repacks.
  // A drag of the book's panes does neither while it goes on: what the map shows stays where it is on the page (measure
  // keeps it there), or the whole project, when that is the view, stays fitted. Nothing flies when it ends: a drag that
  // turned the stage repacks the world at once, and the rules below place the view. Only a stage that was never packed
  // for, or that the book hid, goes to the page's place then, and a stage the drag shut goes there when it shows again,
  // at once if a drag opens it. One never packed for stays blank while a drag opens it, and is packed for the stage the
  // drag leaves, not the 160px it opens at.
  var dragged = false, settling = false, settledSize = null, landing = false, landingEpoch = -1, held = null;
  function wholeView() { return state.focusPart === ROOT && !state.selected && !state.picked; }
  // A drag sends the map to the page's place at once, however late the place's part loads, unless the reader goes
  // elsewhere first: the flight show() starts now, or the one its navigation starts later, lands where it is headed.
  function land() {
    fromBook = null; landing = true;
    show(book.getAttribute("data-map-start") || "");
    landing = false; landingEpoch = navEpoch;
  }
  function resized() {
    if (!stageSize) return;
    measure();
    if (embedded && book.classList.contains("bp-dag-resizing")) {
      dragged = true; settledSize = null;
      if (size.w > 1 && stageSize.w > 1) {
        if (missed) land();
        else if (wholeView()) fitProject(true);
      }
      // Drawn before the frame is painted, so the map never lags its stage by a frame as the edges move.
      render();
      return;
    }
    // The drag's last step can reach the stage after the drag settled, in the same frame; it settled with the rest.
    var late = settledSize && settledSize.w === size.w && settledSize.h === size.h;
    settledSize = null;
    if (late) return;
    // The book hides its stage while it lists statements, or the reader takes its room; the map waits until it shows again.
    if (size.w <= 1) { if (settling) missed = true; return; }
    var turned = (size.w >= size.h) !== (stageSize.w >= stageSize.h);
    if (settling && turned && stageSize.w > 1 && !missed) { repackInPlace(); schedule(); return; }
    var repack = stageSize.w <= 1 || turned;
    if (repack) {
      stageSize = {w: size.w, h: size.h};
      packRoot();
      if (state.local) camera = localCamera(); else if (!embedded) fitProject(true);
    }
    // In the book, a stage that was hidden or repacked goes back to the page's place, and the reading pane opening or
    // closing refits the whole project when that is the view, once the first view is drawn.
    if (embedded && settling && (repack || missed)) land();
    else if (embedded && (repack || missed)) { fromBook = null; show(book.getAttribute("data-map-start") || ""); }
    else if (embedded && !unpainted && wholeView()) fitProject(settling);
    schedule();
  }
  // As the world repacks for a turned stage, these rules place the view. The whole project, when that is the view, is
  // fitted again, and so is a part's page the view still shows as the map framed it, while no result is selected and
  // no part but the page's own is picked. The selected result's card, or else the picked part, if the map draws it with
  // its middle on the stage as the drag began or now, keeps its scale and its place, moved only as far as it takes to
  // show it whole, below a pinned title: a card larger than the stage shows from its top-left corner, and a part larger
  // than the stage gives way. Otherwise a card stays where it is: the statement the reader let go of while the view
  // showed it (until a flight, a pick or a move of the reader's; a turn keeps it), or else the card nearest the stage's
  // centre, looked for inward from the picked part that gave way (from the part around it, where that is closed) or
  // from the part the view is in, or a closed part where no card is nearer. The part the view is in is the one it was
  // in as the drag began, where that holds the one it is in as the drag ends: a drag that narrows the stage from one
  // side moves its middle, which can take a nudged whole project into one of its parts. The statement let go of keeps
  // its width where it carries its title, as a held card does; else the part that search starts from keeps the scale
  // its content is drawn at: a card that is only the nearest, kept at its width, would zoom the view by as much as the
  // repack resized it. A share of a box would land elsewhere in content the repack lays out anew. Then each part from
  // the one that holds the card out to the part the view is in, or to the whole project where that does not hold it,
  // moves, card and all, only as far as it takes to show its content whole where it fits, or to leave no side of the
  // stage empty while that content is cut off on the other; then the view moves only as far as it takes to show the
  // statement let go of whole, as a held card is shown. A pinned title is the one that pins once the view is placed;
  // where it covers the top of its own part's content, cut off at the foot so that settling moves nothing, that content
  // moves down below it.
  // The room left between a held card or part and the stage's edge (px), so its outline shows too.
  var HELD_ROOM = 8;
  function heldItem() { return state.selected ? model.results.get(state.selected) : state.picked ? part(state.picked) : null; }
  function inView(item) {
    return Boolean(item && item.box) && used.has(item.row ? "result:" + item.row.id : "part:" + item.id) &&
      inBox({x: 0, y: 0, w: size.w, h: size.h}, centerOf(screenBox(item.box)));
  }
  // The world's length for one pixel of a part's content at its own size: its cards' scale where it holds results
  // alone, which is below its fit where they share its box, else the unit its content is fitted to the stage the world
  // was packed for at, which a part lays out its parts and its own results' box at; the root's is 1, as the layout
  // packs its regions at the stage's own scale.
  function drawUnit(record) {
    var first = !record.kids.length && record.view && record.view.cards[record.results[0]];
    return record.id === ROOT ? 1 : first ? first.unit : 1 / L.fitCamera(L.contentOf(record.box), stageSize).z;
  }
  // The card nearest the stage's centre, looked for from a part inward: the nearest of the part's own cards and parts,
  // then, where that is an open part, the nearest of its, until a card or a closed part. With the part that holds it.
  function anchorIn(record) {
    var mid = toWorld(size.w / 2, size.h / 2);
    for (;;) {
      var best = null;
      cardsOf(record).map(function (id) { return model.results.get(id); }).concat(record.kids.map(part)).forEach(function (item) {
        if (item && item.box && (!best || distance(item.box, mid) < distance(best.box, mid))) best = item;
      });
      if (!best) return {item: record, owner: record};
      if (!best.kids || !isOpen(best, screenBox(best.box))) return {item: best, owner: record};
      record = best;
    }
  }
  // A part's own cards; a part's own results (ownPart) are its folder's.
  function cardsOf(record) {
    return /#results$/.test(record.id) && part(record.parent) ? part(record.parent).results : record.results;
  }
  // The box around a part's own cards and parts, or its own box when it has none.
  function contentBox(record) {
    var boxes = cardsOf(record).map(function (id) { var entry = model.results.get(id); return entry && entry.box; })
      .concat(record.kids.map(function (id) { return part(id) && part(id).box; })).filter(Boolean);
    if (!boxes.length) return record.box;
    var x0 = Math.min.apply(null, boxes.map(function (b) { return b.x; })), y0 = Math.min.apply(null, boxes.map(function (b) { return b.y; }));
    var x1 = Math.max.apply(null, boxes.map(function (b) { return b.x + b.w; })), y1 = Math.max.apply(null, boxes.map(function (b) { return b.y + b.h; }));
    return {x: x0, y: y0, w: x1 - x0, h: y1 - y0};
  }
  // How far a span on the stage moves so it is not cut off on one side while the stage is empty on the other.
  function settle(start, length, low, high) {
    var end = start + length;
    return start < low && end < high ? Math.min(low - start, high - end) : start > low && end > high ? -Math.min(start - low, end - high) : 0;
  }
  function repackInPlace() {
    // A flight under way lands first, so the place it was headed is the one kept, and what the view shows is found
    // there.
    if (flight) { cancelAnimationFrame(flight.frame); camera = flight.target; flight = null; }
    // An open local graph's layout does not depend on the stage, so the graph stays where it is, as the map does. Only
    // the map behind it packs for the turned stage, and closing the graph places the map in the new packing.
    if (state.local) { stageSize = {w: size.w, h: size.h}; packRoot(); return; }
    render();
    // A page's part picked with one click, which leaves the view where it was, keeps the page framed.
    var page = framed && framed === state.focusPart && !state.selected && (!state.picked || state.picked === framed) ?
      part(framed) : null, item = heldItem();
    if (item && held !== (state.selected || state.picked) && !inView(item)) item = null;
    // A card's scale is its width; a part's is that of the content drawn around it, its own when it is open, else its
    // parent's, where it is a tile.
    var card = Boolean(item && state.selected), scaled = null;
    if (item && !card) scaled = isOpen(item, screenBox(item.box)) ? item : part(item.parent) || part(ROOT);
    var corner = item && toScreen(item.box.x, item.box.y), itemScale = item && camera.k * (card ? item.box.w : drawUnit(scaled));
    var view = dragPart && (dragPart.id === ROOT || chainOf(deepestAtCenter.id).indexOf(dragPart.id) >= 0) ? dragPart : deepestAtCenter;
    var from = scaled || view;
    var gone = deselected && model.results.get(deselected);
    if (gone && !gone.box) gone = null;
    var anchor = gone ? {item: gone, owner: part(gone.home)} : anchorIn(from), b = anchor.item.box;
    var legible = Boolean(gone) && b.w * camera.k >= CARD_TEXT_W;
    var mid = toScreen(b.x + b.w / 2, b.y + b.h / 2), scale = camera.k * (legible ? b.w : drawUnit(from)), room = HELD_ROOM;
    stageSize = {w: size.w, h: size.h};
    packRoot();
    var range = limits(), fit = page && page.box ? contentCamera(page) : null;
    framed = fit ? page.id : null;
    if (fit) { camera = {x: fit.x, y: fit.y, k: clamp(fit.k, range.low, range.high)}; return; }
    if (wholeView()) return fitProject(true);
    // place(top) sets the camera as the rule below says, taking the stage's top edge to be TOP px down.
    var box = item && item.box, k = box && clamp(itemScale / (card ? box.w : drawUnit(scaled)), range.low, range.high);
    var place;
    if (box && box.w && (card || box.w * k <= size.w - 2 * room && box.h * k <= size.h - 2 * room)) {
      place = function (top) {
        var at = [clamp(corner[0], room, Math.max(room, size.w - room - box.w * k)),
          clamp(corner[1], top, Math.max(top, size.h - room - box.h * k))];
        camera = {x: box.x - (at[0] - size.w / 2) / k, y: box.y - (at[1] - size.h / 2) / k, k: k};
      };
    } else {
      b = anchor.item.box;
      if (!b || !b.w) return fitProject(true);
      k = clamp(scale / (legible ? b.w : drawUnit(from)), range.low, range.high);
      place = function (top, pin) {
        camera = {x: b.x + b.w / 2 - (mid[0] - size.w / 2) / k, y: b.y + b.h / 2 - (mid[1] - size.h / 2) / k, k: k};
        // Inner parts first. A move goes no further than the stage's empty side, so what an inner part showed whole
        // stays so.
        for (var level = anchor.owner; level; level = level === view ? null : part(level.parent)) {
          var content = screenBox(contentBox(level)), dy = settle(content.y, content.h, top, size.h - room);
          if (!dy && level === pin && content.y >= 0 && content.y < top) dy = top - content.y;
          camera = {x: camera.x - settle(content.x, content.w, room, size.w - room) / k, y: camera.y - dy / k, k: k};
        }
        if (gone) {
          var shown = screenBox(b);
          camera = {x: camera.x - (clamp(shown.x, room, Math.max(room, size.w - room - shown.w)) - shown.x) / k,
            y: camera.y - (clamp(shown.y, top, Math.max(top, size.h - room - shown.h)) - shown.y) / k, k: k};
        }
      };
    }
    // The title is judged on the view placed: the repack can pin a title that was not pinned, or free one that was.
    place(room);
    render();
    var pin = pinned();
    if (pin) place(L.constants.TITLE_ROOM + room, pin);
  }
  if (window.ResizeObserver) new ResizeObserver(resized).observe(stage);
  function report(error) {
    holdLoads = false; painted();
    state.error = "Something went wrong: " + (error && error.message ? error.message : error) + ". Try again, or reload the page.";
    live.textContent = state.error;
    schedule();
    if (window.console) console.error(error);
  }

  // Where the book sends the map: the roadmap's own id for the whole project, a part, a result, or else (an article
  // that states nothing) the part whose folder holds it. What the map itself just picked is already in view.
  var missed = false;
  function show(id) {
    measure();
    // An empty roadmap draws nothing, and a hidden stage (the book's list) waits until it shows again.
    if (!part(ROOT)) return;
    missed = size.w <= 1;
    if (missed) return;
    if (id && id === fromBook && [state.selected, state.picked, state.focusPart].some(function (at) { return at === id || at === id + "#results"; })) return;
    fromBook = id || null; reading = null;
    // While a local graph is open, the book's next result becomes its focus, and the book showing its focus again (a
    // stage shown or packed again) is no move; anything else closes it. While it is still on the result it opened on,
    // the book going back to the page it showed then, as Back does, restores the map as Escape does.
    var local = state.local;
    if (local && id === local.id) return;
    if (local && local.id === local.first && id === local.before.page) return closeLocal({history: false});
    if (local && model.search && model.search.rowOf.has(id)) return openLocal(id, local.level, {history: false}).catch(report);
    leaveLocal();
    ++hintRun;
    holdLoads = false;
    if (!id || id === "roadmap") return wholeProject();
    // Once search is asked for, the hint saves nothing.
    if (mapPath && unpainted && !model.searchLoading && (id === mapPath.place || onPage(id))) return hinted(id);
    return usualPath(id);
  }
  function usualPath(id) {
    if (knownPart(id)) {
      if (state.selected) select(null, {history: false});
      return goToPart(id, {history: false}).catch(report);
    }
    return arriveById(id, {history: false}).catch(function () {
      var home = nearestPart(id);
      if (state.selected) select(null, {history: false});
      return home ? goToPart(home, {history: false}) : wholeProject();
    }).catch(wholeProject);
  }
  // A result whose card is on the page the hint was written for, as the book shows it: a legacy address naming a result
  // on another page has the book show that page, whose owner is not the hint's place.
  function onPage(id) {
    var source = document.querySelector(".bp-reading-body > .bp-reading-source");
    var owner = source && source.getAttribute("data-autoform-node-id");
    return Boolean(source) && (!owner || owner === mapPath.place) && id.indexOf(mapPath.place + "/") === 0 &&
      Array.prototype.some.call(source.querySelectorAll(".bp-thmwrapper[data-autoform-result]"),
        function (card) { return card.getAttribute("data-autoform-node-id") === id; });
  }
  // The first view of the page's place, or of a result on the page, from the hint: every file of the chain at once
  // (load() asks for the same paths, so each is read once), then the chain itself, each part registered by the file
  // before it and never from search, whose chain may be newer than the page's. The place opens its part, or the chain's
  // last part when the map flattens or leaves the place out, as the usual path would find through search; a result
  // opens only if its file gives it that part. Until the arrival flies or reports, nothing else loads. A later move
  // stops the walk, and a mismatch or a failure before the arrival paints gives way to the usual path.
  function hinted(id) {
    var run = hintRun, ids = mapPath.rows.map(function (row) { return row[0]; }), last = ids[ids.length - 1];
    // An arrival the usual path began for an earlier start gives way, as it does to the usual path.
    navigation();
    holdLoads = true;
    mapPath.rows.forEach(function (row) { fetchJSON("parts/" + row[1]).catch(function () { /* load() asks again */ }); });
    return ids.reduce(function (walk, step) {
      return walk.then(function () {
        if (run !== hintRun) throw new Error("A later move replaced the hinted view");
        if (!part(step)) throw new Error("The map path names " + step + ", which its parent's file does not");
        return load(step);
      });
    }, Promise.resolve()).then(function () {
      if (run !== hintRun) return;
      if (id === mapPath.place && !part(id)) {
        // A place the files put below the chain's end, in a group or a part around it, is the usual path's to find: an
        // old page's place that has moved, or a place the map leaves out under a part whose children it groups.
        if (part(last).kids.some(function (kid) { return /\/~/.test(kid) || id.indexOf(kid + "/") === 0; })) {
          throw new Error("The map path ends above " + id);
        }
        if (state.selected) select(null, {history: false});
        return goToPart(last, {history: false});
      }
      var entry = model.results.get(id);
      if (id !== mapPath.place && !(entry && entry.home === last)) throw new Error("The map path does not hold " + id);
      return usualPath(id);
    }).catch(function (error) {
      if (run !== hintRun) return;
      // Once the arrival has painted, its failure is reported, as the usual path reports one.
      if (!unpainted) return report(error);
      holdLoads = false;
      return usualPath(id);
    });
  }
  // project_map.py names the parts it makes up "region:..." or ".../~n", and the map a part's own results
  // "<part>#results": they, and the map's own root, have no page.
  function hasPage(id) { return id !== ROOT && !/^region:|\/~|#results$/.test(id); }
  // Search lists every part, loaded or not.
  function knownPart(id) { return Boolean(part(id) || model.search && model.search.partById.has(id)); }
  // A page the map has no card for, such as an article that states nothing, opens the part whose folder holds it.
  function nearestPart(id) {
    for (var at = id; at; at = at.slice(0, Math.max(0, at.lastIndexOf("/")))) if (knownPart(at)) return at;
    return null;
  }
  // Where an old address went, from search.json's "moved" (AutoformMapLayout.movedId).
  function movedId(id, result) { return L.movedId(model.search && model.search.data.moved, id, result); }
  // The part an old address names: where it went, or the nearest part the map knows (AutoformMapLayout.livePart).
  function livePart(id) { return L.livePart(model.search && model.search.data.moved, id, knownPart); }
  // Embedded, a part the reader picks, opens or goes up to on the map opens its page in the book, as a picked result
  // does.
  function tell(id) {
    // A part's own results are written on its page.
    if (/#results$/.test(id || "")) id = id.slice(0, -"#results".length);
    if (!embedded || !id || id === fromBook || !hasPage(id)) return;
    fromBook = id;
    // Focus stays on the map, so the part can be opened there next.
    host.dispatchEvent(new CustomEvent("autoform-map-select", {bubbles: true, detail: {id: id, history: "push", focus: false}}));
  }
  // The book's status filter, as the statuses it shows (space-separated; absent for all of them): the map dims the rest,
  // unless the project tracks no Lean.
  var statuses = null;
  function readStatuses() {
    var shown = book.getAttribute("data-map-statuses");
    statuses = shown === null ? null : new Set(shown.split(" ").filter(Boolean));
  }
  // The book also marks on its host whether it has a result selected. When it lets go of the page's result (Escape in
  // its reader) the map does too, and Back to the selection selects it again.
  var bookSelects = embedded && book.classList.contains("bp-dag-has-selection");
  if (embedded && window.MutationObserver) new MutationObserver(function (records) {
    var changed = function (name) { return records.some(function (record) { return record.attributeName === name; }); };
    var start = book.getAttribute("data-map-start") || "", selects = book.classList.contains("bp-dag-has-selection");
    var letGo = bookSelects && !selects, regained = !bookSelects && selects;
    bookSelects = selects;
    // As a drag begins, before its first step changes the stage, the map notes what its view holds and the part it is in
    // (above).
    if (!dragged && book.classList.contains("bp-dag-resizing")) {
      held = inView(heldItem()) ? state.selected || state.picked : null; dragPart = flight ? null : deepestAtCenter;
    }
    if (dragged && !book.classList.contains("bp-dag-resizing")) {
      dragged = false; settling = true; resized(); settling = false; settledSize = {w: size.w, h: size.h};
    }
    if (changed("data-map-statuses")) { readStatuses(); schedule(); }
    if (!model.parts.has(ROOT)) return;
    if (changed("data-map-start")) show(start);
    else if (letGo && state.selected === start) { fromBook = null; if (state.local) closeLocal({history: false, selected: null}); else select(null, {history: false}); }
    else if (regained && state.selected !== start) show(start);
  }).observe(book, {attributes: true, attributeFilter: ["data-map-start", "data-map-statuses", "class"]});
  if (embedded) readStatuses();
  // Embedded, the statement being read lights up on the map: the first one in the book's reading pane that reaches below
  // the pane's top, as the reader scrolls a chapter. One the map has drawn off the stage comes into view. A scroll that
  // comes with a new width is the text reflowing as a pane moves, which the browser scrolls to keep the reader's place: it
  // moves the light, not the camera.
  var reading = null, readingFrame = 0;
  function followReading() {
    var body = document.querySelector(".bp-reading-body");
    if (!body || body.pmFollowed) return;
    body.pmFollowed = true;
    var width = body.clientWidth;
    body.addEventListener("scroll", function () {
      cancelAnimationFrame(readingFrame);
      readingFrame = requestAnimationFrame(function () {
        var reflowed = body.clientWidth !== width, top = body.getBoundingClientRect().top + 40, id = null;
        width = body.clientWidth;
        Array.prototype.some.call(body.querySelectorAll(".bp-thmwrapper[data-autoform-node-id]"), function (card) {
          if (card.getBoundingClientRect().bottom < top) return false;
          id = card.getAttribute("data-autoform-node-id");
          return true;
        });
        if (id === reading) return;
        reading = id; schedule();
        var entry = id && model.results.get(id), b = !reflowed && size.w > 1 && entry && entry.box && screenBox(entry.box);
        if (b && !flight && !state.local && (b.x < 0 || b.y < 0 || b.x + b.w > size.w || b.y + b.h > size.h)) {
          var at = centerOf(entry.box); flyTo({x: at[0], y: at[1], k: camera.k});
        }
      });
    }, {passive: true});
  }

  // ---------------------------------------------------------------- start
  styled.then(function () { return fetchJSON("index.json"); }).then(function (index) {
    if (!L) throw new Error("the map's layout script did not load");
    model.index = index;
    // A project that tracks no Lean has no Lean names to search for.
    if (!tracked()) { search.placeholder = "Search theorems by name"; search.setAttribute("aria-label", search.placeholder); }
    if (!index.regions.length) {
      var nothing = "Nothing is on the map yet: the roadmap has no results.";
      readerInner.replaceChildren(el("p", "pm-kicker", "Whole project"), el("h2", "", plain(index.title)), el("p", "pm-empty", nothing));
      // The stage says so too, for the book, which hides the map's reading pane; there is nothing to move.
      hint.textContent = nothing; hint.classList.add("pm-hint-strong"); top.hidden = true; painted();
      return;
    }
    var root = {id: ROOT, summary: {id: ROOT, title: index.title, results: index.results, status: index.status, parts: index.regions.length, api: [], api_total: 0, imports_total: 0},
      parent: null, data: {children: index.regions, edges: index.region_edges}, loading: null, box: null, ownBox: null, view: null, kids: [], results: []};
    model.parts.set(ROOT, root);
    index.regions.forEach(function (summary) { register(summary, ROOT); });
    measure();
    stageSize = {w: size.w, h: size.h};
    packRoot();
    // The map opens on the whole project, which the reading pane describes until the reader goes somewhere.
    state.focusPart = ROOT;
    fitProject(true);
    renderSide();
    var hash = location.hash.slice(1), params = new URLSearchParams(hash);
    if (embedded) { show(book.getAttribute("data-map-start") || ""); followReading(); schedule(); return; }
    var start = params.get("result") ? arriveById(params.get("result"), {replace: true})
      : params.get("part") ? goToPart(params.get("part"), {replace: true})
      : Promise.resolve(remember(true));
    start.catch(report);
    schedule();
  }).catch(function (error) {
    readerInner.replaceChildren(el("p", "pm-empty", "The map could not load: " + error.message));
    hint.textContent = "The map could not load: " + error.message; hint.classList.add("pm-hint-strong"); painted();
  });
  // Set up: a book whose map script ends without this mark, as when it throws before here, shows a notice of its own.
  host.dataset.pmReady = "1";
})();
