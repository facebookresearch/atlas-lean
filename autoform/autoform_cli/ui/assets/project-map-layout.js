/* Multiscale map layout: pure, synchronous functions over the autoform-project-map/v1 payload.
 * World units are stage pixels at the opening pose. A part's children are packed as if the part
 * were fitted to the stage, so every level reads the same at its own zoom; a parent's box never
 * changes once placed, so zooming in reveals its children inside it, whatever loads first. Pack
 * once per load and refit the camera on resize; re-pack only when the stage turns between portrait
 * and landscape. Edges are [user, used, statement, proof]; routes run from the used part to its
 * user, only through the gaps between boxes, so no route crosses a box or its label.
 */
(function () {
  "use strict";

  // Screen pixels at the zoom where a part is fitted to the stage. A header band holds a 15 px
  // title and a 12 px status line, and a box keeps room below it for what zooming in reveals; a
  // box narrower or shorter than MIN_W by MIN_H gets its label deeper in. GAP is wide enough for
  // a few lanes of routes between neighbouring boxes.
  var BAND = 52, BAND2 = 72, PAD = 12, GAP = 16, MIN_W = 150, MIN_H = 120, ASPECT = 1.6, LANE = 5, RADIUS = 6;
  // Routes' ends are spread over the middle PORT_SPREAD of a box's side, PORT_EDGE of it clear of each end.
  var PORT_EDGE = 0.15, PORT_SPREAD = 0.7;
  // Mean advance of a 15 px semibold title character, for choosing one or two title lines.
  var TITLE_EM = 8.4;
  // The band height a lone title line needs, and a compact one: a 13 px title in a box at
  // least COMPACT_W wide, so narrow parts are still named.
  var LABEL_BAND = 36, COMPACT_BAND = 20, COMPACT_W = 60;
  // The advance between wrapped title lines, and the extra rows the progress and API details take.
  var LINE = 20, COMPACT_LINE = 16, DETAIL_LINE = 18;
  // The most routes a sibling set shows at rest; the rest appear with their parts.
  var MAX_REST = 18;

  function byKey(a, b) { return a < b ? -1 : a > b ? 1 : 0; }
  function inset(rect, d) {
    return {x: rect.x + d, y: rect.y + d, w: Math.max(0, rect.w - 2 * d), h: Math.max(0, rect.h - 2 * d)};
  }
  // World units per screen pixel at the zoom that fits this content box to the stage.
  function unitsPerPixel(content, stage) { return Math.max(content.w / stage.w, content.h / stage.h); }
  // A box's content area; its margin is the padding beside and below it, where routes may run.
  function contentOf(box) {
    var unit = box.unit, band = box.band === undefined ? BAND : box.band, pad = box.pad === undefined ? PAD : box.pad;
    return {x: box.x + pad * unit, y: box.y + band * unit, w: Math.max(0, box.w - 2 * pad * unit),
      h: Math.max(0, box.h - (band + pad) * unit), margin: pad * unit};
  }
  // A title too long for one line at this width takes two, when the box is tall enough for both.
  function bandFor(title, box) {
    var width = box.w / box.unit - 2 * PAD, height = box.h / box.unit;
    return (title || "").length * TITLE_EM > width && height >= BAND2 + PAD ? BAND2 : BAND;
  }

  // Prerequisites first: a weighted greedy feedback-arc order (Eades, Lin and Smyth), so most link
  // weight runs forward. Ties keep the payload's order, which is the book's reading order.
  function dependencyOrder(items, edges) {
    var rank = items.map(function (item) { return item.id; });
    var alive = new Set(rank), before = new Map(), after = new Map();
    rank.forEach(function (id) { before.set(id, new Map()); after.set(id, new Map()); });
    edges.forEach(function (edge) {
      var user = edge[0], used = edge[1], weight = (edge[2] || 0) + (edge[3] || 0);
      if (user === used || !weight || !alive.has(user) || !alive.has(used)) return;
      after.get(used).set(user, (after.get(used).get(user) || 0) + weight);
      before.get(user).set(used, (before.get(user).get(used) || 0) + weight);
    });
    function live(map) {
      var total = 0;
      map.forEach(function (weight, id) { if (alive.has(id)) total += weight; });
      return total;
    }
    var head = [], tail = [];
    while (alive.size) {
      var picked = null, i;
      for (i = 0; i < rank.length && !picked; i++) {
        if (alive.has(rank[i]) && !live(before.get(rank[i]))) { picked = rank[i]; head.push(picked); }
      }
      if (!picked) {
        for (i = rank.length - 1; i >= 0 && !picked; i--) {
          if (alive.has(rank[i]) && !live(after.get(rank[i]))) { picked = rank[i]; tail.push(picked); }
        }
      }
      if (!picked) {
        var best = -Infinity;
        for (i = 0; i < rank.length; i++) {
          if (!alive.has(rank[i])) continue;
          var delta = live(after.get(rank[i])) - live(before.get(rank[i]));
          if (delta > best) { best = delta; picked = rank[i]; }
        }
        head.push(picked);
      }
      alive.delete(picked);
    }
    return head.concat(tail.reverse());
  }

  // Scale values to fill total, none below floor (water-filling); with no room for every floor,
  // the shares even out instead.
  function fill(values, total, floor) {
    var n = values.length, clamped = new Array(n).fill(false), out = values.slice();
    floor = Math.min(floor, total / n);
    for (var round = 0; round <= n; round++) {
      var free = total, weight = 0, i;
      for (i = 0; i < n; i++) { if (clamped[i]) free -= floor; else weight += values[i]; }
      var scale = weight ? free / weight : 0, changed = false;
      for (i = 0; i < n; i++) {
        if (clamped[i]) { out[i] = floor; continue; }
        out[i] = values[i] * scale;
        if (out[i] < floor) { clamped[i] = true; changed = true; }
      }
      if (!changed) break;
    }
    return out;
  }

  // Ordered strip treemap: rows top to bottom, items left to right in the given order. A row closes
  // when the next item would worsen its worst aspect ratio (against ASPECT, since labels run across)
  // or would leave an item narrower than minW. Areas follow the weights where the minimums allow;
  // when the box cannot give every item a readable size, the minimums go and every item keeps a
  // good shape instead, so zooming in makes it readable.
  function strips(order, weightOf, box, minW, minH, aspect) {
    var total = 0;
    order.forEach(function (id) { total += weightOf(id); });
    var scale = total ? box.w * box.h / total : 0;
    function worst(items, area) {
      var height = area / box.w, ratio = 1;
      items.forEach(function (id) {
        var r = weightOf(id) * scale / height / height / aspect;
        ratio = Math.max(ratio, r, 1 / r);
      });
      return ratio;
    }
    function group(perRow) {
      var rows = [], row = [], rowArea = 0;
      order.forEach(function (id) {
        var area = weightOf(id) * scale;
        if (row.length && (row.length >= perRow || worst(row.concat([id]), rowArea + area) > worst(row, rowArea))) {
          rows.push({ids: row, area: rowArea}); row = []; rowArea = 0;
        }
        row.push(id); rowArea += area;
      });
      if (row.length) rows.push({ids: row, area: rowArea});
      // A last row flatter than the merged one joins the row above.
      if (rows.length > 1) {
        var last = rows[rows.length - 1], prev = rows[rows.length - 2], merged = prev.ids.concat(last.ids);
        if (merged.length <= perRow &&
            worst(merged, prev.area + last.area) < Math.max(worst(prev.ids, prev.area), worst(last.ids, last.area))) {
          rows.splice(rows.length - 2, 2, {ids: merged, area: prev.area + last.area});
        }
      }
      return rows;
    }
    var perRow = Math.max(1, Math.floor(box.w / minW)), rows = group(perRow);
    // Too many rows to give each a readable height: merge the neighbours that suffer least.
    var maxRows = Math.max(1, Math.floor(box.h / minH));
    while (rows.length > maxRows) {
      var best = -1, bestCost = Infinity;
      for (var i = 0; i + 1 < rows.length; i++) {
        if (rows[i].ids.length + rows[i + 1].ids.length > perRow) continue;
        var cost = worst(rows[i].ids.concat(rows[i + 1].ids), rows[i].area + rows[i + 1].area);
        if (cost < bestCost) { bestCost = cost; best = i; }
      }
      if (best < 0) break;
      rows.splice(best, 2, {ids: rows[best].ids.concat(rows[best + 1].ids), area: rows[best].area + rows[best + 1].area});
    }
    function place(rows, floorW, floorH) {
      var heights = fill(rows.map(function (r) { return r.area; }), box.h, floorH);
      var rects = {}, y = box.y;
      rows.forEach(function (r, index) {
        var widths = fill(r.ids.map(weightOf), box.w, floorW), x = box.x;
        r.ids.forEach(function (id, k) {
          rects[id] = {x: x, y: y, w: widths[k], h: heights[index], row: index};
          x += widths[k];
        });
        y += heights[index];
      });
      // Each item's zoom, against this level's, at which its box is big enough for its label; a
      // sliver needs a lot. Their geometric mean weighs every item alike, large or small.
      var worst = 0, logs = 0, count = 0;
      for (var id in rects) {
        var r = rects[id], zoom = Math.max(minW / Math.max(r.w, 1e-9), minH / Math.max(r.h, 1e-9));
        worst = Math.max(worst, zoom); logs += Math.log(zoom); count++;
      }
      return {rects: rects, readable: worst <= 1 / 0.99, zoom: Math.exp(logs / count)};
    }
    var kept = place(rows, minW, minH);
    return kept.readable ? [kept] : [kept, place(group(Infinity), 0, 0)];
  }

  // Strips run across a box, or down it as columns. A layout where every item is readable wins,
  // rows first, since they read like text. Otherwise the one whose items become readable soonest
  // as the camera closes in wins: a wide box with one dominant item would otherwise give it a flat
  // full-width row, and a flat box would give its children slivers.
  function transpose(rect) { return {x: rect.y, y: rect.x, w: rect.h, h: rect.w, row: rect.row}; }
  // Area grows with the square root of a part's statements, so a small part stays a usable box
  // beside a large one; the label carries the count.
  function packOrdered(order, weights, titles, content, unit) {
    var gap = GAP * unit, weightOf = function (id) { return Math.sqrt(Math.max(weights.get(id), 1)); };
    var minW = MIN_W * unit + gap, minH = MIN_H * unit + gap;
    var candidates = strips(order, weightOf, content, minW, minH, ASPECT).map(function (layout) {
      return Object.assign(layout, {columns: false});
    });
    strips(order, weightOf, transpose(content), minH, minW, 1 / ASPECT).forEach(function (layout) {
      var rects = {};
      for (var key in layout.rects) rects[key] = transpose(layout.rects[key]);
      candidates.push(Object.assign(layout, {rects: rects, columns: true}));
    });
    var packed = candidates.filter(function (layout) { return layout.readable; })[0] ||
      candidates.reduce(function (best, layout) { return layout.zoom < best.zoom * 0.98 ? layout : best; });
    var rects = packed.rects, columns = packed.columns;
    // Gaps shrink in a row of small items, so a small box keeps its shape instead of vanishing.
    var margin = new Map();
    order.forEach(function (id) {
      var r = rects[id], d = Math.min(gap, 0.25 * r.w, 0.25 * r.h);
      margin.set(r.row, Math.min(margin.has(r.row) ? margin.get(r.row) : gap, d));
    });
    var boxes = {};
    order.forEach(function (id, index) {
      var r = inset(rects[id], margin.get(rects[id].row) / 2), box = {x: r.x, y: r.y, w: r.w, h: r.h, unit: unit,
        row: rects[id].row, axis: columns ? "columns" : "rows"};
      // A box too small for a whole band keeps most of its height for its content, so what it
      // holds still opens as the camera closes in; its label waits until the band is tall enough.
      box.band = Math.min(bandFor(titles.get(id), box), 0.4 * r.h / unit);
      box.pad = Math.min(PAD, 0.1 * Math.min(r.w, r.h) / unit);
      boxes[id] = box;
    });
    Object.defineProperty(boxes, "$readable", {value: packed.readable});
    return boxes;
  }

  function summaries(list) {
    return list.map(function (part) { return {id: part.id, title: part.title, weight: part.results}; });
  }
  function weightsOf(items) { return new Map(items.map(function (item) { return [item.id, item.weight]; })); }
  function titlesOf(items) { return new Map(items.map(function (item) { return [item.id, item.title]; })); }

  // The regions, from index.json, at their native size: the opening pose is zoom 1, top-aligned.
  // When the stage is too short for every region at a readable size (a phone with many regions),
  // the world grows downward and the map scrolls. The returned content box is the area the regions
  // are packed in.
  function packLevels(index, stage) {
    var regions = summaries(index.regions), order = dependencyOrder(regions, index.region_edges || []);
    var height = stage.h, root, content, packed;
    for (var attempt = 0; attempt <= regions.length; attempt++) {
      root = {x: 0, y: 0, w: stage.w, h: height, unit: 1, depth: 0}; content = Object.assign(inset(root, PAD), {margin: PAD});
      packed = packOrdered(order, weightsOf(regions), titlesOf(regions), content, 1);
      if (packed.$readable) break;
      height += MIN_H + GAP;
    }
    var boxes = {};
    for (var id in packed) boxes[id] = Object.assign({depth: 1, parent: null}, packed[id]);
    return {root: root, content: content, boxes: boxes};
  }

  // The links between a part's children that the map draws at rest, as edges [user, used, statement, proof]. Children
  // are linked so densely that drawing every link would join nearly every pair, so the weights choose: a pair linked
  // both ways keeps its heavier side; each child keeps the links from the at most DAG_IN children it uses most, each
  // weighing at least DAG_SHARE of its heaviest; each cycle left loses its lightest link; and a link the others imply
  // (reachable through kept links) goes. What is left is a DAG.
  var DAG_IN = 3, DAG_SHARE = 0.25;
  // The fewest children laid out in layers; fewer, or ones the kept links between them mostly leave out, keep their
  // strips, as do layers whose boxes would read worse than LAYERS_READ of the strips' middle box, or whose own-results
  // box would show its cards smaller than LAYERS_READ of their size in strips.
  var LAYERS_FROM = 4, LAYERS_READ = 0.9;
  function partDag(ids, edges) {
    var alive = new Set(ids), sums = new Map();
    edges.forEach(function (edge) {
      var user = edge[0], used = edge[1];
      if (user === used || !alive.has(user) || !alive.has(used)) return;
      var key = used + "\u0000" + user, sum = sums.get(key) || sums.set(key, [user, used, 0, 0]).get(key);
      sum[2] += edge[2] || 0; sum[3] += edge[3] || 0;
    });
    function weight(edge) { return edge[2] + edge[3]; }
    var into = new Map();
    sums.forEach(function (edge, key) {
      var back = sums.get(edge[0] + "\u0000" + edge[1]);
      if (!weight(edge) || (back && (weight(back) > weight(edge) || (weight(back) === weight(edge) && edge[1] > edge[0])))) return;
      (into.get(edge[0]) || into.set(edge[0], []).get(edge[0])).push(edge);
    });
    var kept = [];
    ids.forEach(function (id) {
      var list = (into.get(id) || []).sort(function (a, b) { return weight(b) - weight(a) || byKey(a[1], b[1]); });
      list.slice(0, DAG_IN).forEach(function (edge) { if (weight(edge) >= DAG_SHARE * weight(list[0])) kept.push(edge); });
    });
    function cycle() {
      var next = new Map(), state = new Map(), path = [];
      kept.forEach(function (edge) { (next.get(edge[1]) || next.set(edge[1], []).get(edge[1])).push(edge); });
      function visit(id) {
        state.set(id, 1);
        var out = next.get(id) || [];
        for (var k = 0; k < out.length; k++) {
          var to = out[k][0];
          path.push(out[k]);
          if (state.get(to) === 1) {
            var from = path.map(function (edge) { return edge[1]; }).lastIndexOf(to);
            return path.slice(from);
          }
          if (!state.has(to)) { var found = visit(to); if (found) return found; }
          path.pop();
        }
        state.set(id, 2);
        return null;
      }
      for (var k = 0; k < ids.length; k++) if (!state.has(ids[k])) { var found = visit(ids[k]); if (found) return found; }
      return null;
    }
    for (var loop = cycle(); loop; loop = cycle()) {
      var lightest = loop.reduce(function (a, b) { return weight(b) < weight(a) ? b : a; });
      kept.splice(kept.indexOf(lightest), 1);
    }
    function reaches(from, to, skip) {
      var seen = new Set([from]), stack = [from];
      while (stack.length) {
        var at = stack.pop();
        for (var k = 0; k < kept.length; k++) {
          var edge = kept[k];
          if (edge === skip || edge[1] !== at || seen.has(edge[0])) continue;
          if (edge[0] === to) return true;
          seen.add(edge[0]); stack.push(edge[0]);
        }
      }
      return false;
    }
    return kept.filter(function (edge) { return !reaches(edge[1], edge[0], edge); })
      .sort(function (a, b) { return byKey(a[1] + "\u0000" + a[0], b[1] + "\u0000" + b[0]); });
  }

  // A part's children in layers, as the result view lays out results: a child sits in a row below the children it keeps
  // links from, so the at-rest links (partDag) run down. Each layer takes rows of its own, at most `cols` boxes wide,
  // its boxes ordered under the boxes they use (barycentres), and every box has one size, the one that reads best in
  // content, nearest ASPECT times as wide as it is tall where several read alike; null when no number of columns leaves
  // the rows any height. The rows start at the content's top and centre across it, every other one an eighth of a step
  // to the left and the rest as far right, so the middle of a gap in one row never lines up with the middle of a box in
  // the next, where a route down the gap and a route into the box would read as one line. Boxes are shaped as
  // packOrdered shapes them and carry their layer, so the rest of the map treats them alike and knows them. The routes'
  // margin is the content's, inside the part's box.
  function packLayered(order, dag, titles, content, unit) {
    var layer = new Map(order.map(function (id) { return [id, 0]; })), uses = new Map();
    dag.forEach(function (edge) { (uses.get(edge[0]) || uses.set(edge[0], []).get(edge[0])).push(edge[1]); });
    for (var pass = 0; pass < order.length; pass++) {
      dag.forEach(function (edge) { layer.set(edge[0], Math.max(layer.get(edge[0]), layer.get(edge[1]) + 1)); });
    }
    var layers = [];
    order.forEach(function (id) { var l = layer.get(id); (layers[l] || (layers[l] = [])).push(id); });
    layers = layers.filter(Boolean);
    var gapX = 2 * GAP * unit, gapY = 2 * GAP * unit, best = null;
    for (var cols = 1; cols <= Math.max(1, Math.min(order.length, 12)); cols++) {
      var rows = layers.reduce(function (total, list) { return total + Math.ceil(list.length / cols); }, 0);
      // Rows a quarter of a step apart need that much more width: a quarter of a box and a quarter of a gap.
      var extra = rows > 1 ? 0.25 : 0;
      var w = (content.w - (cols - 1 + extra) * gapX) / (cols + extra), h = (content.h - (rows - 1) * gapY) / rows;
      if (w <= 0 || h <= 0) continue;
      var score = Math.min(w / (MIN_W * unit), h / (MIN_H * unit), 1) + 1e-3 * Math.min(w / h / ASPECT, ASPECT * h / w);
      if (!best || score > best.score + 1e-9) best = {cols: cols, rows: rows, w: w, h: h, score: score};
    }
    if (!best) return null;
    // Boxes no taller than ASPECT times their width nor wider than ASPECT squared times their height; the room left
    // goes between the rows and around the whole.
    var tileW = Math.min(best.w, ASPECT * ASPECT * best.h), tileH = Math.min(best.h, ASPECT * tileW);
    var stepX = tileW + gapX, stepY = best.rows > 1 ? Math.min(tileH + 3 * gapY, (content.h - tileH) / (best.rows - 1)) : 0;
    var top = content.y, shift = best.rows > 1 ? stepX / 8 : 0;
    var centre = new Map(), boxes = {}, row = 0;
    layers.forEach(function (list, index) {
      // A box with nothing above it keeps its place in the order, spread across the content.
      var at = new Map(), key = new Map();
      list.forEach(function (id, k) {
        var xs = (uses.get(id) || []).filter(function (u) { return centre.has(u); }).map(function (u) { return centre.get(u); });
        at.set(id, k);
        key.set(id, xs.length ? xs.reduce(function (s, x) { return s + x; }, 0) / xs.length : content.x + (k + 0.5) * content.w / list.length);
      });
      list = list.slice().sort(function (a, b) { return key.get(a) - key.get(b) || at.get(a) - at.get(b); });
      for (var k = 0; k < list.length; k += best.cols) {
        var slice = list.slice(k, k + best.cols), width = slice.length * tileW + (slice.length - 1) * gapX;
        var left = content.x + (content.w - width) / 2 + (row % 2 ? shift : -shift);
        slice.forEach(function (id, j) {
          var b = {x: left + j * stepX, y: top + row * stepY, w: tileW, h: tileH, unit: unit, row: row, axis: "rows", layer: index};
          b.band = Math.min(bandFor(titles.get(id), b), 0.4 * b.h / unit);
          b.pad = Math.min(PAD, 0.1 * Math.min(b.w, b.h) / unit);
          boxes[id] = b; centre.set(id, b.x + b.w / 2);
        });
        row++;
      }
    });
    var area = {x: content.x, y: top, w: content.w, h: tileH + (best.rows - 1) * stepY, margin: Math.min(gapX, content.margin), localEnds: true};
    return {boxes: boxes, area: area, readable: Math.min(tileW / (MIN_W * unit), tileH / (MIN_H * unit))};
  }

  // A part's children inside its box, when its file loads. A part that also holds results of its
  // own opens with an "own results" box, keyed by the part id with "#results" appended; beside
  // other children it has a band for the page's title for it, and alone it is the part's whole
  // content. Beside other children it takes its place in their dependency order, by the links
  // between its results and theirs, and comes first where that leaves the order open. The links
  // partDag keeps are routed through the gaps once, on the result's `$routes`. Where the ones
  // between two children reach at least half of four or more children, the children are laid out
  // in layers (packLayered), unless that leaves their boxes, or the part's own result cards, much
  // harder to read than strips; otherwise they are packed as strips by their size, which then also
  // say how big each is.
  function packPart(partData, box, stage) {
    var items = summaries(partData.children || []), own = (partData.results || []).length;
    var id = partData.part.id, ownId = id + "#results", content = contentOf(box), boxes = {};
    var unit = unitsPerPixel(content, stage);
    if (!items.length) {
      if (own) boxes[ownId] = Object.assign({depth: box.depth + 1, parent: id, own: true, unit: unit, row: 0, band: 0, pad: 0}, content);
      return boxes;
    }
    var edges = own ? (partData.edges || []).concat(ownEdges(partData)) : partData.edges || [];
    var order = dependencyOrder(own ? [{id: ownId}].concat(items) : items, edges);
    var weights = weightsOf(items), titles = titlesOf(items);
    if (own) weights.set(ownId, own);
    var dag = order.length > 1 ? partDag(order, edges) : [], linked = new Set();
    dag.forEach(function (edge) { if (edge[0] !== ownId && edge[1] !== ownId) { linked.add(edge[0]); linked.add(edge[1]); } });
    var layered = items.length >= LAYERS_FROM && linked.size * 2 >= items.length ? packLayered(order, dag, titles, content, unit) : null;
    var strips = packOrdered(order, weights, titles, content, unit);
    if (layered) {
      var reads = Object.keys(strips).map(function (key) {
        return Math.min(strips[key].w / (MIN_W * unit), strips[key].h / (MIN_H * unit));
      }).sort(function (a, b) { return a - b; });
      if (layered.readable < LAYERS_READ * Math.min(1, reads[reads.length >> 1]) ||
          (own && cardScale(partData, layered.boxes[ownId]) < LAYERS_READ * cardScale(partData, strips[ownId]))) layered = null;
    }
    var packed = layered ? layered.boxes : strips;
    for (var child in packed) {
      boxes[child] = Object.assign({depth: box.depth + 1, parent: id}, packed[child]);
      if (child === ownId) boxes[child].own = true;
    }
    // The at-rest links, routed once here, as the boxes never move, and the zoom from which the map draws them.
    var area = Object.assign(layered ? layered.area : Object.assign({}, content), {trunks: true});
    var routes = dag.length ? clearRoutes(boxes, dag, area) : [];
    Object.defineProperty(boxes, "$routes", {value: routes});
    Object.defineProperty(boxes, "$routeZoom", {value: routeZoom(routes, unit)});
    return boxes;
  }

  // The routes of a part's kept links, each with its stroke's `width` in pixels, thicker for more links. Where two
  // routes between four different boxes run along one axis, closer than a lane end to end, their strokes keep at least
  // a pixel apart at the part's fit: on one line they would read as a link that isn't there, and side by side as one
  // band. Of two that would not, the heavier keeps its place and the lighter goes, and the rest are routed again.
  function clearRoutes(boxes, edges, area) {
    var unit = boxes[Object.keys(boxes)[0]].unit;
    for (;;) {
      var routes = bundleEdges(boxes, edges, area, true), kept = [], gone = new Set(), legs = legsOfRoutes(routes);
      var most = routes.reduce(function (top, route) { return Math.max(top, route.weight); }, 1);
      routes.forEach(function (route) { route.width = 1 + 2 * Math.sqrt(route.weight / most); });
      routes.slice().sort(function (p, q) { return q.weight - p.weight || byKey(p.from + p.to, q.from + q.to); }).forEach(function (route) {
        if (kept.some(function (other) { return crowdedBelow(route, other, legs, unit) > 1; })) gone.add(route.to + "\u0000" + route.from);
        else kept.push(route);
      });
      if (!gone.size) return routes;
      // Either way round, so each pass drops at least one link.
      edges = edges.filter(function (edge) { return !gone.has(edge[0] + "\u0000" + edge[1]) && !gone.has(edge[1] + "\u0000" + edge[0]); });
    }
  }
  // The zoom, as a share of the part's fit, below which two routes between four different boxes crowd as clearRoutes
  // tells it, their strokes as wide in pixels at every zoom while their lanes close up: 0 when they never do.
  function crowdedBelow(p, q, legs, unit) {
    if (p.from === q.from || p.from === q.to || p.to === q.from || p.to === q.to) return 0;
    var room = (p.width + q.width) / 2 + 1, below = 0;
    legs.get(p).forEach(function (a) {
      legs.get(q).forEach(function (b) {
        if (a.axis !== b.axis) return;
        var apart = Math.abs(a.at - b.at) / unit, ends = (Math.max(a.lo, b.lo) - Math.min(a.hi, b.hi)) / unit;
        below = Math.max(below, Math.min(room / apart, ends > 0 ? LANE / ends : Infinity));
      });
    });
    return below;
  }
  // The least zoom (the camera's, 1 / unit at the part's fit) from which no two of a part's routes crowd: at most
  // 1 / unit, since clearRoutes keeps them apart at the fit.
  function routeZoom(routes, unit) {
    var legs = legsOfRoutes(routes), least = 0;
    routes.forEach(function (p, i) {
      for (var j = i + 1; j < routes.length; j++) least = Math.max(least, crowdedBelow(p, routes[j], legs, unit));
    });
    return least / unit;
  }
  function legsOfRoutes(routes) { return new Map(routes.map(function (route) { return [route, legsOf(route.points)]; })); }
  // An orthogonal polyline's legs, each as the axis it runs along, where it lies across it, and its span along it.
  function legsOf(points) {
    var legs = [];
    for (var k = 0; k + 3 < points.length; k += 2) {
      var x0 = points[k], y0 = points[k + 1], x1 = points[k + 2], y1 = points[k + 3];
      legs.push(Math.abs(x1 - x0) <= Math.abs(y1 - y0) ? {axis: "y", at: x0, lo: Math.min(y0, y1), hi: Math.max(y0, y1)}
        : {axis: "x", at: y0, lo: Math.min(x0, x1), hi: Math.max(x0, x1)});
    }
    return legs;
  }

  // How large a part's own result cards come out in its own-results box, as the map lays them out (layoutCommunity),
  // against their size with the part fitted to the stage: at most 1.
  function cardScale(partData, box) {
    var cards = layoutCommunity(partData.results, partData.result_edges || [], [], box).cards;
    return cards[partData.results[0].id].unit / box.unit;
  }

  // The links between a part's own results and its children, as edges [user, used, statement,
  // proof] between its "#results" box and each child, weighed as the payload weighs its children's
  // edges. The payload files none: a child's result and one of the part's own share the part as
  // their common ancestor. Each comes from one of the part's boundary edges, whose other end's
  // chain of parts (`outside`, outermost first) names the child holding it.
  function ownEdges(partData) {
    var id = partData.part.id, ownId = id + "#results", chains = new Map(), pairs = new Map();
    var mine = new Set((partData.results || []).map(function (row) { return row.id; }));
    (partData.outside || []).forEach(function (row) { chains.set(row[0], row[2]); });
    (partData.boundary_edges || []).forEach(function (edge) {
      var userMine = mine.has(edge[0]);
      if (userMine === mine.has(edge[1])) return;
      var chain = chains.get(userMine ? edge[1] : edge[0]) || [], at = chain.indexOf(id);
      if (at < 0 || at + 1 >= chain.length) return;
      var ends = userMine ? [ownId, chain[at + 1]] : [chain[at + 1], ownId], key = ends.join("\n");
      var weights = pairs.get(key) || pairs.set(key, [ends[0], ends[1], 0, 0]).get(key);
      weights[2] += edge[2] || 0; weights[3] += edge[3] || 0;
    });
    return Array.from(pairs.values());
  }

  // One route per linked sibling pair, from the used part to its user; a pair linked both ways is
  // one route with a head at each end, its source the heavier side's used part. Unless everyRoute
  // is set, only the central routes are marked `rest`, at most four for every five boxes and never
  // more than MAX_REST: heaviest first, preferring routes that reach boxes no such route reaches
  // yet. Every route has an orthogonal path through the gaps of area, never in a band.
  function bundleEdges(boxes, edges, area, everyRoute) {
    var pairs = new Map();
    edges.forEach(function (edge) {
      var user = edge[0], used = edge[1];
      if (!boxes[user] || !boxes[used] || user === used) return;
      var a = used < user ? used : user, b = used < user ? user : used, key = a + "\u0000" + b;
      if (!pairs.has(key)) pairs.set(key, {a: a, b: b, ab: [0, 0], ba: [0, 0]});
      var pair = pairs.get(key), side = used === a ? pair.ab : pair.ba;
      side[0] += edge[2] || 0; side[1] += edge[3] || 0;
    });
    var routes = Array.from(pairs.keys()).sort(byKey).map(function (key) {
      var pair = pairs.get(key), forward = pair.ab[0] + pair.ab[1], backward = pair.ba[0] + pair.ba[1];
      var flip = backward > forward, main = flip ? pair.ba : pair.ab, other = flip ? pair.ab : pair.ba;
      var weight = forward + backward;
      return {from: flip ? pair.b : pair.a, to: flip ? pair.a : pair.b, both: forward > 0 && backward > 0,
        weights: [main[0], main[1], other[0], other[1]], kind: main[0] + other[0] > 0 ? "statement" : "proof",
        weight: weight, rest: false};
    });
    var byWeight = routes.slice().sort(function (p, q) { return q.weight - p.weight || byKey(p.from + p.to, q.from + q.to); });
    var budget = everyRoute ? Infinity : Math.min(MAX_REST, Math.max(1, Math.round(Object.keys(boxes).length * 0.8))), shown = 0;
    var reached = new Set();
    // Routes between two unreached boxes first, then routes reaching one, then the heaviest others.
    [2, 1, 0].forEach(function (fresh) {
      byWeight.forEach(function (route) {
        var count = (reached.has(route.from) ? 0 : 1) + (reached.has(route.to) ? 0 : 1);
        if (route.rest || shown >= budget || count < fresh) return;
        route.rest = true; shown++; reached.add(route.from); reached.add(route.to);
      });
    });
    if (routes.length) {
      var first = boxes[routes[0].from];
      if (first.axis === "columns") {
        // Route in the transposed picture, where the columns are rows, then turn it back.
        var flipped = {};
        for (var id in boxes) flipped[id] = Object.assign({}, boxes[id], transpose(boxes[id]));
        // Transposed, the left margin is the top one, which is the parent's band: never route there.
        routeThroughGaps(routes, flipped, Object.assign(transpose(area), {margin: area.margin, trunks: area.trunks}), true);
        routes.forEach(function (route) {
          for (var k = 0; k < route.points.length; k += 2) {
            var t = route.points[k]; route.points[k] = route.points[k + 1]; route.points[k + 1] = t;
          }
        });
      } else routeThroughGaps(routes, boxes, area);
    }
    return routes;
  }

  // The gaps of a strip layout: a corridor between each pair of rows and below the last, and in
  // each row the gaps between neighbours plus the side margins. A route leaves its source through
  // the side facing its target, runs along corridors and down or up through row gaps, and enters
  // its target the same way. Routes sharing a corridor or gap take separate lanes.
  function routeThroughGaps(routes, boxes, area, noLeftMargin) {
    var ids = Object.keys(boxes), unit = boxes[ids[0]].unit, rows = [];
    ids.forEach(function (id) {
      var box = boxes[id], r = box.row || 0;
      if (!rows[r]) rows[r] = {top: Infinity, bottom: -Infinity, ids: []};
      rows[r].top = Math.min(rows[r].top, box.y); rows[r].bottom = Math.max(rows[r].bottom, box.y + box.h);
      rows[r].ids.push(id);
    });
    rows = rows.filter(Boolean);
    var rowOf = new Map();
    rows.forEach(function (row, r) {
      row.ids.sort(function (p, q) { return boxes[p].x - boxes[q].x; });
      row.ids.forEach(function (id) { rowOf.set(id, r); });
    });
    var margin = area.margin === undefined ? PAD * unit : area.margin;
    var left = area.x - margin / 2, right = area.x + area.w + margin / 2, floor = area.y + area.h + margin / 2;
    // corridor[c] lies above row c (c = 1 .. rows.length - 1) or below the last row (c = rows.length).
    function corridorY(c) { return c < rows.length ? (rows[c - 1].bottom + rows[c].top) / 2 : (rows[c - 1].bottom + floor) / 2; }
    function corridorWidth(c) { return c < rows.length ? rows[c].top - rows[c - 1].bottom : floor - rows[c - 1].bottom; }
    // The passages through row r: the margins and the gaps between neighbours. With area.localEnds, also just past the
    // row's own ends where a short row leaves room, so a route skips it there rather than round the whole layout.
    function passages(r) {
      var list = [{x: right, width: margin, key: "R"}];
      if (!noLeftMargin) list.push({x: left, width: margin, key: "L"});
      var row = rows[r].ids;
      if (area.localEnds) {
        var first = boxes[row[0]], last = boxes[row[row.length - 1]];
        if (first.x - area.x > margin) list.push({x: first.x - margin / 2, width: margin, key: "<" + r});
        if (area.x + area.w - last.x - last.w > margin) list.push({x: last.x + last.w + margin / 2, width: margin, key: ">" + r});
      }
      for (var k = 0; k + 1 < row.length; k++) {
        var a = boxes[row[k]], b = boxes[row[k + 1]];
        list.push({x: (a.x + a.w + b.x) / 2, width: b.x - a.x - a.w, key: String(k)});
      }
      return list;
    }
    var hSegments = new Map(), vSegments = new Map();
    // A route's leg along a corridor or through a passage, in the lane list of its gap; lanes() sets its offset.
    function leg(route, map, key, a, b, width, step) {
      if (!map.has(key)) map.set(key, {width: width, list: []});
      var entry = map.get(key);
      entry.width = Math.min(entry.width, width);
      Object.assign(step, {lo: Math.min(a, b), hi: Math.max(a, b), route: route, offset: 0});
      entry.list.push(step); route.legs.push(step);
    }
    routes.forEach(function (route) {
      var a = boxes[route.from], b = boxes[route.to], ra = rowOf.get(route.from), rb = rowOf.get(route.to);
      var ax = a.x + a.w / 2, bx = b.x + b.w / 2;
      route.legs = [];
      if (ra === rb) {
        var row = rows[ra].ids, ia = row.indexOf(route.from), ib = row.indexOf(route.to);
        if (Math.abs(ia - ib) === 1) {
          route.direct = ia < ib ? ["right", "left"] : ["left", "right"];
          return;
        }
        // Same row, not neighbours: along the corridor below the row.
        route.sides = ["bottom", "bottom"];
        leg(route, hSegments, ra + 1, ax, bx, corridorWidth(ra + 1), {h: ra + 1, from: ax, to: bx});
        return;
      }
      var down = rb > ra;
      route.sides = down ? ["bottom", "top"] : ["top", "bottom"];
      var c = down ? ra + 1 : ra, x = ax;
      // Walk through the rows between source and target, one corridor and one passage at a time.
      for (var r = down ? ra + 1 : ra - 1; down ? r < rb : r > rb; r += down ? 1 : -1) {
        var options = passages(r), pick = null, cost = Infinity;
        options.forEach(function (p) {
          var d = Math.abs(p.x - x) + Math.abs(p.x - bx);
          if (d < cost - 1e-9) { cost = d; pick = p; }
        });
        leg(route, hSegments, c, x, pick.x, corridorWidth(c), {h: c, from: x, to: pick.x});
        var next = down ? c + 1 : c - 1;
        // A leg reaches halfway into the corridors on either side, so its lane is shared with every leg in the same
        // column, whatever the row: the side margins line up across all rows.
        leg(route, vSegments, pick.x.toFixed(3), corridorY(c), corridorY(next), pick.width, {x: pick.x, from: c, to: next});
        x = pick.x; c = next;
      }
      leg(route, hSegments, c, x, bx, corridorWidth(c), {h: c, from: x, to: bx});
    });
    // Lanes: greedy interval colouring per corridor, centred in it. With area.trunks, the legs of routes from one box
    // share a lane, so a box used by many draws one trunk that branches to each user rather than a lane for each. A
    // crowded corridor can't keep every lane a few pixels apart, so the `rest` routes take their lanes first and get
    // slots spread across the corridor; the others fill the slots between.
    function lanes(map) {
      map.forEach(function (entry) {
        var tracks = [], resting = 0;
        [true, false].forEach(function (rest) {
          entry.list.filter(function (item) { return !!item.route.rest === rest; })
            .sort(function (p, q) { return p.lo - q.lo || q.route.weight - p.route.weight; })
            .forEach(function (item) {
              var track = tracks.find(function (t) {
                return t.every(function (o) {
                  return o.hi <= item.lo - LANE * unit || o.lo >= item.hi + LANE * unit || (area.trunks && o.route.from === item.route.from);
                });
              });
              if (!track) { track = []; tracks.push(track); }
              track.push(item); item.track = tracks.indexOf(track);
            });
          if (rest) resting = tracks.length;
        });
        var count = tracks.length, spacing = Math.min(LANE * unit, entry.width * 0.85 / Math.max(count, 1)), slots = [], taken = [];
        // Resting tracks at evenly spread slots, the rest in the free slots left to right.
        for (var t = 0; t < resting; t++) { slots[t] = Math.round((t + 0.5) * count / resting - 0.5); taken[slots[t]] = true; }
        for (var free = 0; t < count; t++) { while (taken[free]) free++; slots[t] = free; taken[free] = true; }
        entry.list.forEach(function (item) { item.offset = (slots[item.track] - (count - 1) / 2) * spacing; });
      });
    }
    lanes(hSegments); lanes(vSegments);
    // Ports: spread over the middle of each side, ordered by where each route goes next.
    var ports = new Map();
    routes.forEach(function (route) {
      var a = boxes[route.from], b = boxes[route.to];
      var s = route.direct || route.sides, legs = route.legs;
      var nextA = route.direct ? b.y + b.h / 2 : legs.length ? legs[0].to : 0;
      var nextB = route.direct ? a.y + a.h / 2 : legs.length ? legs[legs.length - 1].from : 0;
      [[route.from, s[0], nextA, 0], [route.to, s[1], nextB, 1]].forEach(function (end) {
        var key = end[0] + "\u0000" + end[1];
        if (!ports.has(key)) ports.set(key, []);
        // A trunk leaves its box from one port.
        if (area.trunks && !end[3] && ports.get(key).some(function (slot) { return !slot.end; })) {
          ports.get(key).push({route: route, end: 0, toward: end[2], shared: true});
          return;
        }
        ports.get(key).push({route: route, end: end[3], toward: end[2]});
      });
    });
    ports.forEach(function (list, key) {
      var parts = key.split("\u0000"), box = boxes[parts[0]], side = parts[1];
      var own = list.filter(function (slot) { return !slot.shared; }), trunk = null;
      own.sort(function (p, q) { return p.toward - q.toward || byKey(p.route.from + p.route.to, q.route.from + q.route.to); });
      own.forEach(function (slot, i) {
        var t = PORT_EDGE + PORT_SPREAD * (i + 1) / (own.length + 1);
        var point = side === "top" ? [box.x + box.w * t, box.y] : side === "bottom" ? [box.x + box.w * t, box.y + box.h] :
          side === "left" ? [box.x, box.y + box.h * t] : [box.x + box.w, box.y + box.h * t];
        slot.route[slot.end ? "endPort" : "startPort"] = point;
        if (!slot.end) trunk = point;
      });
      list.forEach(function (slot) { if (slot.shared) slot.route.startPort = trunk; });
    });
    // Boxes above and below a corridor spread their ports independently, so a port on one could meet a port on the
    // other across it, and the two stubs would read as one line. Each corridor's ports keep a lane apart, inside their
    // own faces: one sweep pushes right, a second pulls back from the faces' ends. A route's own two ends may meet, and
    // the route runs straight across.
    var facing = new Map();
    ports.forEach(function (list, key) {
      var parts = key.split("\u0000"), box = boxes[parts[0]], side = parts[1];
      if (side !== "top" && side !== "bottom") return;
      var corridor = rowOf.get(parts[0]) + (side === "bottom" ? 1 : 0);
      if (!facing.has(corridor)) facing.set(corridor, []);
      list.forEach(function (slot) {
        facing.get(corridor).push({point: slot.route[slot.end ? "endPort" : "startPort"], route: slot.route, lo: box.x + box.w * 0.1,
          hi: box.x + box.w * 0.9});
      });
    });
    facing.forEach(function (items) {
      items.sort(function (p, q) { return p.point[0] - q.point[0]; });
      var apart = function (p, q) {
        return p.route === q.route || (area.trunks && p.point === q.point) ? 0 : LANE * unit;
      };
      for (var i = 1; i < items.length; i++) {
        items[i].point[0] = Math.min(items[i].hi, Math.max(items[i].point[0], items[i - 1].point[0] + apart(items[i - 1], items[i])));
      }
      for (i = items.length - 2; i >= 0; i--) {
        items[i].point[0] = Math.max(items[i].lo, Math.min(items[i].point[0], items[i + 1].point[0] - apart(items[i], items[i + 1])));
      }
    });
    routes.forEach(function (route) {
      var s = route.startPort, e = route.endPort, points = [s[0], s[1]];
      if (route.direct) {
        var y = (s[1] + e[1]) / 2;
        points.push(s[0], y, e[0], y);
      } else {
        var x = s[0], y0 = null;
        route.legs.forEach(function (leg) {
          if (leg.h !== undefined) {
            y0 = corridorY(leg.h) + leg.offset;
            points.push(x, y0);
          } else {
            x = leg.x + leg.offset;
            points.push(x, y0);
          }
        });
        points.push(e[0], y0);
      }
      points.push(e[0], e[1]);
      route.points = simplify(points, 1e-6 * unit);
      route.radius = RADIUS * unit;
      delete route.startPort; delete route.endPort; delete route.legs; delete route.sides; delete route.direct;
    });
  }

  // Drop repeated and collinear points from an orthogonal polyline, to within `near`.
  function simplify(points, near) {
    var out = [];
    for (var i = 0; i < points.length; i += 2) {
      var n = out.length;
      if (n >= 2 && Math.abs(out[n - 2] - points[i]) < near && Math.abs(out[n - 1] - points[i + 1]) < near) continue;
      if (n >= 4) {
        var ax = out[n - 4], ay = out[n - 3], bx = out[n - 2], by = out[n - 1];
        if ((Math.abs(ax - bx) < near && Math.abs(bx - points[i]) < near) ||
            (Math.abs(ay - by) < near && Math.abs(by - points[i + 1]) < near)) { out[n - 2] = points[i]; out[n - 1] = points[i + 1]; continue; }
      }
      out.push(points[i], points[i + 1]);
    }
    return out;
  }

  // A view's links implied by others show only around a selected result, so they are routed the
  // first time `implied` is read. Out here, the getter keeps alive only what routing them needs,
  // not the scratch state of the layout that made the view.
  function routeImpliedWhenRead(view, cards, implied, area) {
    var routes = null;
    Object.defineProperty(view, "implied", {enumerable: true, get: function () {
      return routes || (routes = bundleEdges(cards, implied, area, true));
    }});
    return view;
  }

  // The result view inside a part, in the explorer's style: prerequisites above their users, each
  // cycle condensed into one layer, links implied by others hidden at rest and kept for selection.
  // Cards keep one size (CARD_W by CARD_H at the zoom where the part is fitted, or smaller when
  // many share the box) and sit in rows of at most `cols`, chosen to fill the box best. Links to
  // results outside the part become per-card stub counts. Returns {cards, routes, implied,
  // impliedLinks, stubs, fold}.
  var CARD_W = 200, CARD_H = 64, COL_GAP = 24, ROW_GAP = 40;
  function layoutCommunity(results, resultEdges, boundaryEdges, ownBox) {
    // An own box beside other children keeps its band for its title.
    var box = ownBox.band ? Object.assign(contentOf(ownBox), {unit: ownBox.unit}) : ownBox;
    var ids = results.map(function (result) { return result.id; }), at = new Map();
    ids.forEach(function (id, index) { at.set(id, index); });
    var n = ids.length, after = ids.map(function () { return []; });
    var links = [];
    (resultEdges || []).forEach(function (edge) {
      var user = at.get(edge[0]), used = at.get(edge[1]);
      if (user === undefined || used === undefined || user === used) return;
      after[used].push(user); links.push(edge);
    });
    // Strongly connected components (Tarjan, iterative), numbered in reverse topological order.
    var index = 0, stack = [], onStack = new Array(n).fill(false), low = new Array(n), num = new Array(n).fill(-1);
    var component = new Array(n).fill(-1), components = [];
    for (var root = 0; root < n; root++) {
      if (num[root] >= 0) continue;
      var work = [[root, 0]];
      num[root] = low[root] = index++; stack.push(root); onStack[root] = true;
      while (work.length) {
        var frame = work[work.length - 1], v = frame[0];
        if (frame[1] < after[v].length) {
          var w = after[v][frame[1]++];
          if (num[w] < 0) { num[w] = low[w] = index++; stack.push(w); onStack[w] = true; work.push([w, 0]); }
          else if (onStack[w]) low[v] = Math.min(low[v], num[w]);
          continue;
        }
        work.pop();
        if (work.length) low[work[work.length - 1][0]] = Math.min(low[work[work.length - 1][0]], low[v]);
        if (low[v] === num[v]) {
          var members = [], x;
          do { x = stack.pop(); onStack[x] = false; component[x] = components.length; members.push(x); } while (x !== v);
          components.push(members.sort(function (a, b) { return a - b; }));
        }
      }
    }
    // Layers by longest path from the prerequisites; Tarjan's numbering is reverse topological.
    var count = components.length, layer = new Array(count).fill(0), next = components.map(function () { return new Set(); });
    for (v = 0; v < n; v++) after[v].forEach(function (u) { if (component[u] !== component[v]) next[component[v]].add(component[u]); });
    for (var c = count - 1; c >= 0; c--) next[c].forEach(function (d) { layer[d] = Math.max(layer[d], layer[c] + 1); });
    // Transitive reduction between components: keep c -> d unless d is reached another way. A link
    // used only in a proof says nothing about what a statement needs, so a statement link is implied
    // only by a chain of statement links, and a link used only in proofs by any chain.
    function reduction(next) {
      var reach = components.map(function () { return new Set(); }), kept = components.map(function () { return new Set(); });
      for (var c = 0; c < count; c++) {
        var targets = Array.from(next[c]).sort(function (a, b) { return layer[a] - layer[b] || b - a; });
        targets.forEach(function (d) {
          if (!reach[c].has(d)) kept[c].add(d);
          reach[c].add(d); reach[d].forEach(function (e) { reach[c].add(e); });
        });
      }
      return kept;
    }
    // Components join every link's ends, so a cycle closed by a link used only in proofs would let a
    // statement chain run through it; the graph loader refuses dependency cycles, so a blueprint's map has none.
    var stated = components.map(function () { return new Set(); });
    links.forEach(function (edge) {
      var cu = component[at.get(edge[0])], cv = component[at.get(edge[1])];
      if (edge[2] > 0 && cu !== cv) stated[cv].add(cu);
    });
    var kept = reduction(next), keptStated = reduction(stated);
    // Rows: each layer's components in payload order, a cycle's members side by side, wrapped at
    // cols without splitting a cycle that fits one row; then barycentre sweeps.
    var byLayer = [];
    for (c = count - 1; c >= 0; c--) {
      if (!byLayer[layer[c]]) byLayer[layer[c]] = [];
      byLayer[layer[c]].push(components[c]);
    }
    byLayer = byLayer.filter(Boolean).map(function (list) { return list.sort(function (a, b) { return a[0] - b[0]; }); });
    // Layered rows keep every layer on rows of its own; folded rows flow the same reading order
    // into rows like text, for a deep map in a wide box. Layered wins unless folding fits a
    // quarter better.
    function layered(cols) {
      var rows = [];
      byLayer.forEach(function (list) {
        var row = [];
        list.forEach(function (members) {
          if (row.length && row.length + members.length > cols && members.length <= cols) { rows.push(row); row = []; }
          members.forEach(function (member) {
            if (row.length === cols) { rows.push(row); row = []; }
            row.push(member);
          });
        });
        if (row.length) rows.push(row);
      });
      return rows;
    }
    var reading = [].concat.apply([], byLayer.map(function (list) { return [].concat.apply([], list); }));
    function folded(cols) {
      var rows = [];
      for (var k = 0; k < reading.length; k += cols) rows.push(reading.slice(k, k + cols));
      return rows;
    }
    var best = null;
    for (var cols = 1; cols <= Math.max(1, Math.min(n, 12)); cols++) {
      [[layered(cols), 1.25, false], [folded(cols), 1, true]].forEach(function (candidate) {
        var rows = candidate[0], width = cols * CARD_W + (cols - 1) * COL_GAP;
        var height = rows.length * CARD_H + (rows.length - 1) * ROW_GAP + 2 * PAD;
        var fit = Math.min(box.w / (width + 2 * PAD), box.h / height), score = fit * candidate[1];
        if (!best || score > best.score + 1e-9) best = {cols: cols, rows: rows, width: width, height: height, fit: fit, score: score, fold: candidate[2]};
      });
    }
    var rowsOf = best.rows, rowOf = new Array(n), slot = new Array(n);
    rowsOf.forEach(function (row, r) { row.forEach(function (member, k) { rowOf[member] = r; slot[member] = k; }); });
    // Direct links run inside a cycle or survive the reduction for their kind; the others are implied by them.
    var direct = [], implied = [];
    links.forEach(function (edge) {
      var cu = component[at.get(edge[0])], cv = component[at.get(edge[1])];
      (cu === cv || (edge[2] > 0 ? keptStated : kept)[cv].has(cu) ? direct : implied).push(edge);
    });
    var shown = direct.map(function (edge) { return [at.get(edge[1]), at.get(edge[0])]; });
    for (var sweep = 0; sweep < (best.fold ? 0 : 4); sweep++) {
      var downward = sweep % 2 === 0;
      for (var r = downward ? 1 : rowsOf.length - 2; downward ? r < rowsOf.length : r >= 0; r += downward ? 1 : -1) {
        var row = rowsOf[r], centre = new Map();
        row.forEach(function (member) {
          var near = shown.filter(function (pair) { return downward ? pair[1] === member && rowOf[pair[0]] < r : pair[0] === member && rowOf[pair[1]] > r; })
            .map(function (pair) { return slot[downward ? pair[0] : pair[1]]; });
          centre.set(member, near.length ? near.reduce(function (a, b) { return a + b; }, 0) / near.length : slot[member]);
        });
        row.sort(function (a, b) { return centre.get(a) - centre.get(b) || a - b; });
        row.forEach(function (member, k) { slot[member] = k; });
      }
    }
    // Scale to the box, never past the size cards have when the part is fitted to the stage.
    var scale = Math.min(best.fit, box.unit);
    var x0 = box.x + (box.w - (best.width + 2 * PAD) * scale) / 2 + PAD * scale, y0 = box.y + PAD * scale;
    var cards = {};
    rowsOf.forEach(function (row, r) {
      var indent = (best.cols - row.length) * (CARD_W + COL_GAP) / 2;
      row.forEach(function (member, k) {
        cards[ids[member]] = {x: x0 + (indent + k * (CARD_W + COL_GAP)) * scale, y: y0 + r * (CARD_H + ROW_GAP) * scale,
          w: CARD_W * scale, h: CARD_H * scale, unit: scale, row: r};
      });
    });
    var area = {x: x0, y: y0, w: best.width * scale, h: (rowsOf.length * CARD_H + (rowsOf.length - 1) * ROW_GAP) * scale};
    // Every result route shows: the reduction already chose them.
    var routes = bundleEdges(cards, direct, area, true);
    var stubs = {};
    (boundaryEdges || []).forEach(function (edge) {
      var inside = at.has(edge[0]) ? edge[0] : at.has(edge[1]) ? edge[1] : null;
      if (inside === null || (at.has(edge[0]) && at.has(edge[1]))) return;
      var entry = stubs[inside] || (stubs[inside] = {uses: 0, usedBy: 0});
      if (inside === edge[0]) entry.uses++; else entry.usedBy++;
    });
    // impliedLinks: the implied links themselves, unrouted, for a view that marks what the map leaves out.
    return routeImpliedWhenRead({cards: cards, routes: routes, stubs: stubs, fold: best.fold, impliedLinks: implied}, cards, implied, area);
  }

  // Labels for the boxes on screen at this camera. A box at least MIN_W wide whose band holds a title
  // line gets a full label; one at least COMPACT_W wide gets a compact one (13 px lines);
  // deeper boxes gain theirs as the camera closes in. A box whose band is still too thin, but whose
  // height has room for the line, gets it as an overlay over its top. An overlay covers the top of
  // its box's content, so a descendant's label under it moves just below it, or goes when its box
  // has no room there. A box running above the stage's top (`stage.top`, below whatever the page
  // pins there) keeps its title in view there, as an overlay, while the box has room for it, unless
  // it holds the stage's centre or is the pinned part (`stage.pinned`) or around it. Labels come shallowest first. A box in `closed` (an object keyed by id) shows nothing inside, so its
  // title may wrap down the whole box: `lines` is the most it can take.
  function placeLabels(boxes, camera, stage, closed) {
    var labels = [], placed = {}, top = stage.top || 0, pinned = {};
    for (var at = stage.pinned; at && boxes[at]; at = boxes[at].parent) pinned[at] = true;
    Object.keys(boxes).sort(function (a, b) { return (boxes[a].depth || 0) - (boxes[b].depth || 0) || byKey(a, b); }).forEach(function (id) {
      var box = boxes[id];
      var x = (box.x - camera.x) * camera.z, y = (box.y - camera.y) * camera.z;
      var w = box.w * camera.z, h = box.h * camera.z, band = box.band * box.unit * camera.z, pad = box.pad * box.unit * camera.z;
      if (x >= stage.w || y >= stage.h || x + w <= 0 || y + h <= top || !box.band) return;
      var compact = w < 0.9 * MIN_W, need = compact ? COMPACT_BAND : 0.9 * LABEL_BAND;
      if (w < COMPACT_W) return;
      var inBand = band >= need;
      if (!inBand && h < (compact ? COMPACT_BAND : LABEL_BAND)) return;
      // How many lines the title takes in a band `b` tall, and whether the results line shows under it.
      function fill(b) {
        return {lines: !compact && box.band === BAND2 && b >= 0.9 * BAND2 ? 2 : 1,
          detail: !compact && inBand && Math.min(b, h) >= 0.9 * BAND ? "meta" : "title"};
      }
      var label = Object.assign({id: id, x: x + pad, y: y, w: w - 2 * pad, band: inBand ? band : need, overlay: !inBand, compact: compact}, fill(band));
      // The title as an overlay at `at`, when the box has room for it there.
      function moveTo(at) {
        if (at + need > y + h) return false;
        Object.assign(label, {y: at, band: need, overlay: true, lines: 1, detail: "title", held: false});
        return true;
      }
      // A title held at the stage's top keeps its band's height, up to BAND2, and its lines and results line, while the
      // box has room, and gives them up as the box leaves, so the page draws it as in its band until the box is going.
      function hold(at) {
        if (!moveTo(at)) return false;
        if (inBand && !compact) Object.assign(label, fill(label.band = Math.max(need, Math.min(band, BAND2, y + h - at))));
        label.held = true;
        return true;
      }
      // The pinned part, the parts around it and the box around the stage's centre hold the view, which the page's trail
      // and pinned title name, so only the boxes beside it keep their titles at the top.
      var around = pinned[id] || x <= stage.w / 2 && x + w >= stage.w / 2 && y <= stage.h / 2 && y + h >= stage.h / 2;
      if (y < top && !around && !hold(top)) return;
      // Outermost first, so a title moved below one cover is then checked against the covers inside it.
      var chain = [];
      for (var up = box.parent; up && boxes[up]; up = boxes[up].parent) chain.unshift(up);
      for (var i = 0; i < chain.length; i++) {
        var cover = placed[chain[i]];
        // An in-band label sits above its box's content, so only an overlay can cover a descendant.
        if (!cover || !cover.overlay) continue;
        var bottom = cover.y + cover.band;
        if (label.y >= bottom || label.y + label.band <= cover.y || label.x >= cover.x + cover.w || label.x + label.w <= cover.x) continue;
        if (!moveTo(bottom)) return;
      }
      // The first title line's baseline, where the page draws it.
      label.baseline = label.y + Math.min(30, label.band / 2 + (compact ? 5 : 6));
      if (closed && closed[id]) {
        // The details follow the last line, and a line's descent stays inside the box.
        var first = label.baseline - label.y + (compact ? 4 : 5);
        var room = y + h - pad - label.y - (label.detail === "meta" ? DETAIL_LINE : 0);
        label.lines = Math.max(label.lines, 1 + Math.floor((room - first) / (compact ? COMPACT_LINE : LINE)));
      }
      labels.push(label); placed[id] = label;
    });
    return labels;
  }

  // Local graphs are packed in columns. Route in the transposed picture so a
  // connection crossing several columns stays between their cards.
  function routeColumns(routes, boxes) {
    var ids = Object.keys(boxes);
    if (!ids.length || !routes.length) return [];
    var columns = Array.from(new Set(ids.map(function (id) { return boxes[id].x; }))).sort(function (a, b) { return a - b; });
    var flipped = {}, x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    ids.forEach(function (id) {
      var box = boxes[id];
      flipped[id] = {x: box.y, y: box.x, w: box.h, h: box.w, unit: 1, row: columns.indexOf(box.x)};
      x0 = Math.min(x0, box.y); y0 = Math.min(y0, box.x);
      x1 = Math.max(x1, box.y + box.h); y1 = Math.max(y1, box.x + box.w);
    });
    var planned = routes.map(function (route) { return Object.assign({weight: 1}, route); });
    routeThroughGaps(planned, flipped, {x: x0, y: y0, w: x1 - x0, h: y1 - y0, margin: 80, localEnds: true});
    planned.forEach(function (route) {
      for (var i = 0; i < route.points.length; i += 2) {
        var x = route.points[i]; route.points[i] = route.points[i + 1]; route.points[i + 1] = x;
      }
    });
    return planned;
  }

  // How long a box's side must be for `count` routes' ends on it to be `gap` apart. The facing sweep can move an end up
  // to a lane toward another route's end across the gap, so the ends are spread a lane wider.
  function sideFor(count, gap) { return (gap + LANE) * (count + 1) / PORT_SPREAD; }

  // Where an address went that the map no longer has, from search.json's "moved", which render writes from the move
  // ledger: "folders" maps an old folder to its live one and "pages" an old page to its live one. A page goes with the
  // nearest folder above it that moved, unless it has an entry of its own. Null when nothing there names it.
  function movedId(moved, id, result) {
    var own = Object.prototype.hasOwnProperty;
    if (!moved || typeof moved !== "object" || typeof id !== "string") return null;
    var exact = result ? moved.pages : moved.folders, folders = moved.folders;
    if (exact && typeof exact === "object" && own.call(exact, id) && typeof exact[id] === "string") return exact[id];
    if (!folders || typeof folders !== "object") return null;
    for (var at = id.slice(0, Math.max(0, id.lastIndexOf("/"))); at; at = at.slice(0, Math.max(0, at.lastIndexOf("/")))) {
      if (own.call(folders, at) && typeof folders[at] === "string") return folders[at] + id.slice(at.length);
    }
    return null;
  }
  // The part an address names, which `known` may not accept, as an old link names one: where it went (movedId), else
  // the part that held a group the map made up ("<part>/~n", renumbered whenever its level changes), else the nearest
  // part above it that `known` accepts. Null when there is none.
  function livePart(moved, id, known) {
    if (known(id)) return id;
    var to = movedId(moved, id, false);
    if (to && known(to)) return to;
    var group = /^(.*)\/~\d+$/.exec(id);
    if (group && known(group[1])) return group[1];
    for (var at = to || (group ? group[1] : id); at; at = at.slice(0, Math.max(0, at.lastIndexOf("/")))) {
      if (known(at)) return at;
    }
    return null;
  }

  // The camera that fits a box to the stage, centred.
  function fitCamera(box, stage) {
    var z = Math.min(stage.w / box.w, stage.h / box.h);
    return {x: box.x + box.w / 2 - stage.w / 2 / z, y: box.y + box.h / 2 - stage.h / 2 / z, z: z};
  }

  // The camera for opening a part: its content fitted to the stage, or up to twice as close when
  // most of its children would be too small to label there. Closer in, the view starts at the
  // content's top, leaving TITLE_ROOM pixels above it for the page to pin the part's title, since
  // the band itself has scrolled off, and at its left, where reading starts; children in layers
  // centre their rows across the content (packLayered), so there it centres on them. Given the cards
  // of the part's own results, it comes no closer than keeps one of them whole on the stage,
  // wherever their box falls in the order.
  var TITLE_ROOM = 44;
  function focusCamera(box, children, stage, cards) {
    var content = contentOf(box), fit = fitCamera(content, stage), needs = [], lo = Infinity, hi = -Infinity, layers = false;
    for (var id in children) {
      var child = children[id];
      if (child.band) needs.push(Math.max(0.9 * MIN_W / child.w, 0.9 * LABEL_BAND / (child.band * child.unit)));
      if (child.layer !== undefined) layers = true;
      lo = Math.min(lo, child.x); hi = Math.max(hi, child.x + child.w);
    }
    needs.sort(function (a, b) { return a - b; });
    var z = Math.min(needs.length ? needs[Math.floor(needs.length / 2)] : 0, 2 * fit.z), middle = (lo + hi) / 2;
    if (cards && cards.length) {
      z = Math.min(z, cards.reduce(function (most, card) {
        var across = layers ? stage.w / 2 / Math.max(middle - card.x, card.x + card.w - middle) : (stage.w - PAD) / (card.x + card.w - content.x);
        var down = (stage.h - TITLE_ROOM) / (card.y + card.h - content.y);
        return Math.max(most, Math.min(across, down));
      }, 0));
    }
    if (z <= fit.z) return fit;
    return {x: layers ? middle - stage.w / 2 / z : content.x - PAD / z, y: content.y - TITLE_ROOM / z, z: z};
  }

  var api = {packLevels: packLevels, packPart: packPart, bundleEdges: bundleEdges, layoutCommunity: layoutCommunity,
    placeLabels: placeLabels, fitCamera: fitCamera, focusCamera: focusCamera, contentOf: contentOf, dependencyOrder: dependencyOrder,
    routeColumns: routeColumns, sideFor: sideFor, partDag: partDag, movedId: movedId, livePart: livePart,
    constants: {BAND: BAND, GAP: GAP, MIN_W: MIN_W, MIN_H: MIN_H, LINE: LINE, COMPACT_LINE: COMPACT_LINE, TITLE_EM: TITLE_EM,
      TITLE_ROOM: TITLE_ROOM}};
  window.AutoformMapLayout = api;
})();
