"""Multiresolution data for the whole-project map.

The map shows one project at several scales: regions (authored areas, or the
top-level chapters when a project has none), then the mathematical parts inside
them, then individual results. This module turns the records and typed
dependencies that the search index already publishes into small files the map
loads one level at a time, so no reader downloads the whole library to see its
outline.

Collection and pagination scopes organise files, not mathematics. They are
flattened away; a result keeps its collection as a facet.

A part's public API is the set of its results that results outside it use. Each
part lists its most-used exports and counts the rest, and sibling parts carry
the typed links between them.

A build whose dependency sections the Lean wrote also says where each link
comes from (ORIGINS): the Lean, or a page that records it by hand.
"""

from __future__ import annotations

import hashlib
import json
import re
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Mapping, Sequence
from pathlib import Path

# No level holds more parts than GROUP_LIMIT: a wider part's children are nested in generated groups, so no level is a
# field of tiles. The limit, and the navigations by which a folder lends its parts to the part above it, are
# autoform_cli.map_levels', which audit reads too.
from ..map_levels import FLATTENED as _FLATTENED
from ..map_levels import GROUP_LIMIT
from . import site_index

SCHEMA = "autoform-project-map/v1"
# Under dependencies/, which every site holds and render owns, so a blueprint's own map/ chapter keeps its name.
MAP_DIRECTORY = "dependencies/map/data"
TOP_EXPORTS = 8
# A part names at most this many of the parts it builds on, and of the parts that use it.
TOP_LINKS = 8
# A part whose subtree holds at most this many results ships them in its own file.
LEAF_RESULTS = 400
# Parts share 256 files by the first byte of their id's hash, so the files a site gets are known before the map is
# built, and render can guard each one.
SHARDS = 256
_REGION = "region:"
_ROOT = "~roadmap"
# Where a link comes from, by where its two ends are declared, in a build whose dependency sections the Lean wrote:
# planned, a link a page records by hand; compiled, between two of the project's declarations; bridge, from one of the
# project's declarations to a Mathlib one; mathlib, between two Mathlib declarations. A link from a Mathlib declaration
# to one of the project's is planned: the Lean cannot write one. A link's code is its origin's position here.
ORIGINS = ("planned", "compiled", "bridge", "mathlib")
_ORIGIN = {("project", "project"): 1, ("project", "mathlib"): 2, ("mathlib", "mathlib"): 3}

Relation = tuple[str, str, int, int]
# (user, used): an ``## Informally uses`` link, which status does not count.
InformalLink = tuple[str, str]
# A part, or a group still to be made: what it holds.
_Tree = str | list["_Tree"]


def part_file(part_id: str) -> str:
    """The shard file that holds a part, stable across rebuilds so caches and links survive them."""
    return f"{hashlib.sha256(part_id.encode('utf-8')).digest()[0] * SHARDS // 256:02x}.json"


def map_paths() -> tuple[str, ...]:
    """Every file the map can write, relative to the site's root, whatever the project holds."""
    return (f"{MAP_DIRECTORY}/index.json", f"{MAP_DIRECTORY}/search.json", f"{MAP_DIRECTORY}/relations.json",
            *(f"{MAP_DIRECTORY}/parts/{shard:02x}.json" for shard in range(SHARDS)))


def build_project_map(
    records: Sequence[Mapping[str, object]], relations: Iterable[Relation], *, tracks_lean: bool = True,
    informal: Iterable[InformalLink] = (), old_addresses: Mapping[str, Mapping[str, str]] | None = None,
    overwide_out: list[tuple[str, str, int]] | None = None, declared_in: Mapping[str, str] | None = None,
) -> dict[str, object]:
    """Return ``{relative path: payload}`` for the map of one project.

    ``records`` are search-index entries with at least ``id``, ``kind``,
    ``title`` and ``parent`` (an id); results are the entries whose ``result``
    is true (or, without that flag, every non-scope entry). ``relations`` are
    ``(user, used, statement links, proof links)`` between record ids. ``records_from_view`` gives each pair of results
    once, as a statement link when the user's statement uses the other and as a proof link otherwise, so the weights
    of a link between parts count pairs of results.

    Records arrive in reading order (the book's own order); every level keeps it,
    so the layout can fall back on it wherever dependencies leave a tie.
    A result whose ``fully_proved`` is true counts in the ``fully_proved`` of the whole project and of every part that
    holds it, beside their ``results``, as the home page's "Fully proved" figure counts statements. Unless every result
    says whether it is (``records_from_view`` does; search-index entries do not), the map counts none.
    With ``tracks_lean=False`` the index says the project tracks no Lean, and the map shows no Lean progress.
    ``informal`` are ``(user, used)`` informal links between record ids. They add no weight to any part, link or
    export: a result's part lists them as ``informal_edges``, and ``relations.json`` as ``informal``, only when there
    are any.
    ``old_addresses`` is where old addresses lead now (autoform_cli.moved.map_table): ``{"folders": {old: new},
    "pages": {old: new}}``, an old folder's id with the live folder it leads to and an old page's id with the live page
    or folder it leads to. ``search.json`` keeps it, each map sorted, as its ``"moved"``, which the map follows for an
    id it does not know (project-map-layout.js, movedId); without a moved address it has no such key.
    A part with more parts directly below it than GROUP_LIMIT shows them in generated groups (``"grouped": true``),
    each titled by its parent and its place among them, ``"<parent>, k of n"``: pages of the level, not a
    classification. ``overwide_out``, when given, receives each such part's id, title and number of parts below it.
    ``declared_in`` maps each record whose dependency sections the Lean wrote to where its declaration is,
    ``"project"`` or ``"mathlib"``. Each relation then has an origin (ORIGINS) from its two ends: compiled from a
    project declaration to another, bridge from a project declaration to a Mathlib one, mathlib from a Mathlib
    declaration to another, and planned otherwise. A link between parts follows its totals with a statement and a
    proof count for each of compiled, bridge and mathlib, less the trailing pairs that are zero; planned is what they
    leave of the totals. A link between results gets its origin's code as a fifth value unless it is planned. The
    index lists ORIGINS as its ``"origins"`` only when some link has a code, so a map whose links are all planned is
    the map without ``declared_in``.
    """
    declared = dict(declared_in or {})
    if unknown := sorted(set(declared.values()) - {"project", "mathlib"}):
        raise ValueError(f"a declaration is in the project or in Mathlib, not {unknown[0]!r}")
    by_id = {str(record["id"]): record for record in records}
    order = {key: index for index, key in enumerate(by_id)}
    roots = [key for key, record in by_id.items() if record.get("parent") in (None, "")]
    if len(roots) != 1:
        raise ValueError(f"a project map needs exactly one root, found {len(roots)}")
    root = roots[0]
    children: dict[str, list[str]] = defaultdict(list)
    for key, record in by_id.items():
        parent = record.get("parent")
        if parent not in (None, "") and str(parent) in by_id:
            children[str(parent)].append(key)

    def is_result(record: Mapping[str, object]) -> bool:
        flag = record.get("result")
        return flag is True if isinstance(flag, bool) else record.get("kind") != "scope"

    part_parent: dict[str, str] = {}
    home: dict[str, str] = {}
    facet: dict[str, str] = {}

    def walk(node: str, part: str, collection: str | None) -> None:
        for child in children.get(node, ()):
            record = by_id[child]
            if record.get("kind") == "scope":
                navigation = record.get("navigation")
                if navigation in _FLATTENED:
                    walk(child, part, str(record.get("title")) if navigation == "collection" else collection)
                else:
                    part_parent[child] = part
                    walk(child, child, collection)
            elif is_result(record):
                home[child] = part
                if collection:
                    facet[child] = collection

    walk(root, root, None)
    # A source text's track is provenance, which the book lists under Browse: the map draws one only when it holds results.
    holding: set[str] = set()
    for part in home.values():
        while part != root and part not in holding:
            holding.add(part)
            part = part_parent[part]

    def sourced(part: str) -> bool:
        while part != root:
            if by_id[part].get("navigation") == "source":
                return True
            part = part_parent[part]
        return False

    for part in [part for part in part_parent if part not in holding and sourced(part)]:
        del part_parent[part]
    taken = set(by_id)

    def fresh(base: str) -> str:
        # A generated part never takes an authored id, or the authored part would become its own parent.
        key = base
        while key in taken:
            key += "~"
        taken.add(key)
        return key

    title = {part: str(by_id[part].get("title") or part) for part in part_parent}
    title[root] = str(by_id[root].get("title") or root)
    # Results written straight into the root (a flat roadmap, or a few beside the chapters) get a part of their own,
    # since the root has no file and the map opens on parts.
    loose = [result for result, part in home.items() if part == root]
    if loose:
        holder = fresh(f"{root}/~results")
        has_chapters = any(parent == root for parent in part_parent.values())
        part_parent[holder] = root
        title[holder] = "Outside the chapters" if has_chapters else title[root]
        for result in loose:
            home[result] = holder

    def own_area(part: str) -> str | None:
        area = by_id.get(part, {}).get("area")
        return str(area) if area else None

    def inherited(part: str) -> str | None:
        # The nearest area set on a part or above it; the root's describes the whole project, not a region.
        while part != root:
            if own_area(part):
                return own_area(part)
            part = part_parent[part]
        return None

    chapters = sorted(part for part, parent in part_parent.items() if parent == root)
    # A part deeper down that names another chapter's area belongs to that area, with its subtree. An area no chapter
    # names is a finer one inside the area around it (ATLAS's geometry chapters name their fields), and stays put.
    top_areas = {own_area(chapter) for chapter in chapters} - {None}
    moved = sorted(part for part, parent in part_parent.items()
                   if parent != root and own_area(part) in top_areas and own_area(part) != inherited(parent))
    area_of = {part: area for part in chapters + moved if (area := own_area(part))}
    if len(set(area_of.values())) >= 2:
        members: dict[str, list[str]] = defaultdict(list)
        for part in chapters + moved:
            members[area_of.get(part, "Other")].append(part)
        for area, inside_area in members.items():
            # An area holding a single part adds a level without adding structure: the part stands for it.
            if len(inside_area) == 1:
                part_parent[inside_area[0]] = root
                continue
            region = fresh(_REGION + area)
            part_parent[region] = root
            title[region] = area
            for part in inside_area:
                part_parent[part] = region

    def chain(part: str) -> list[str]:
        out: list[str] = []
        while part != root:
            out.append(part)
            part = part_parent[part]
        return out  # nearest first

    def aggregate() -> tuple:
        chains = {result: chain(part) for result, part in home.items()}
        inside: dict[str, list[str]] = defaultdict(list)
        for result, parts in chains.items():
            for part in parts:
                inside[part].append(result)
        exports: dict[str, Counter[str]] = defaultdict(Counter)
        imports: dict[str, set[str]] = defaultdict(set)
        # A link's statement and proof totals, then a statement and a proof count for each origin after planned.
        pair: dict[tuple[str, str], list[int]] = defaultdict(lambda: [0] * (2 * len(ORIGINS)))
        internal: dict[str, list[list[object]]] = defaultdict(list)
        boundary: dict[str, list[list[object]]] = defaultdict(list)
        # The other parts each part builds on and is used by, at its own depth, with the results involved there.
        uses: dict[str, dict[str, set[str]]] = defaultdict(lambda: defaultdict(set))
        used_by: dict[str, dict[str, set[str]]] = defaultdict(lambda: defaultdict(set))
        for user, used, statement, proof in relations:
            if user not in chains or used not in chains or user == used:
                continue
            origin = _ORIGIN.get((declared.get(user), declared.get(used)), 0)
            user_parts, used_parts = chains[user], chains[used]
            user_set, used_set = set(user_parts), set(used_parts)
            for part in used_parts:
                if part not in user_set:
                    exports[part][used] += 1
            for part in user_parts:
                if part not in used_set:
                    imports[part].add(used)
            top_user, top_used = user_parts[::-1], used_parts[::-1]
            # Each side names the other's part at its own depth, or the other's deepest when that is shallower.
            for level, part in enumerate(top_user):
                other = top_used[min(level, len(top_used) - 1)]
                if part not in used_set and other not in user_set:
                    uses[part][other].add(used)
            for level, part in enumerate(top_used):
                other = top_user[min(level, len(top_user) - 1)]
                if part not in user_set and other not in used_set:
                    used_by[part][other].add(user)
            # The aggregated edge belongs to the two siblings just below the common ancestor.
            depth = 0
            while depth < min(len(top_user), len(top_used)) and top_user[depth] == top_used[depth]:
                depth += 1
            if depth < len(top_user) and depth < len(top_used):
                weights = pair[(top_user[depth], top_used[depth])]
                weights[0] += statement
                weights[1] += proof
                if origin:
                    weights[2 * origin] += statement
                    weights[2 * origin + 1] += proof
            row = [user, used, statement, proof]
            if origin:
                row.append(origin)
            if home[user] == home[used]:
                internal[home[user]].append(row)
            else:
                boundary[home[user]].append(row)
                boundary[home[used]].append(row)
        return chains, inside, exports, imports, pair, internal, boundary, uses, used_by

    relations = list(relations)
    chains, inside, exports, imports, pair, internal, boundary, uses, used_by = aggregate()
    # Between two results, each once: they are listed, never weighed.
    informal_links = sorted(
        {(str(user), str(used)) for user, used in informal if user in home and used in home and user != used}
    )

    def first_positions() -> dict[str, int]:
        # A part reads from where its first record appears: its own scope, or the earliest result inside it.
        first = {part: order.get(part, len(order)) for part in part_parent}
        for result, parts in chains.items():
            for part in parts:
                first[part] = min(first[part], order[result])
        return first

    synthetic: set[str] = set()
    wide = _group_wide_parts(part_parent, title, inside, pair, synthetic, first_positions(), fresh)
    if wide:
        chains, inside, exports, imports, pair, internal, boundary, uses, used_by = aggregate()
    if overwide_out is not None:
        overwide_out.extend((part, title[part], count) for part, count in wide)
    first = first_positions()
    status = {part: Counter(str(by_id[result].get("status")) for result in results) for part, results in inside.items()}
    # Only the publisher says whether a result is fully proved (records_from_view); records that do not, such as
    # search-index entries, give no count rather than a wrong one.
    counted = all(type(by_id[result].get("fully_proved")) is bool for result in home)
    fully_proved = {
        part: sum(by_id[result].get("fully_proved") is True for result in results) for part, results in inside.items()
    }

    kids: dict[str, list[str]] = defaultdict(list)
    for part, parent in part_parent.items():
        kids[parent].append(part)
    for parent in kids:
        kids[parent].sort(key=lambda part: (first[part], title[part], part))

    # A generated group has no name of its own: it takes its parent's, with its place among the groups the map shows
    # there, so that its title says what it is, one page of a level too wide to show at once.
    def paginate(parent: str) -> None:
        groups = [part for part in kids.get(parent, ()) if part in synthetic]
        for number, group in enumerate(groups, start=1):
            title[group] = f"{title[parent]}, {number} of {len(groups)}"
        for part in kids.get(parent, ()):
            paginate(part)

    paginate(root)

    def summary(part: str) -> dict[str, object]:
        exported = exports.get(part, Counter())
        return {
            "id": part, "title": title[part], "results": len(inside.get(part, ())),
            "status": dict(sorted(status.get(part, Counter()).items())),
            **({"fully_proved": fully_proved.get(part, 0)} if counted else {}), "parts": len(kids.get(part, ())),
            "api": [[result, str(by_id[result].get("title")), uses] for result, uses in exported.most_common(TOP_EXPORTS)],
            "api_total": len(exported), "imports_total": len(imports.get(part, ())),
            "file": part_file(part),
            **({"grouped": True} if part in synthetic else {}),
        }

    def links(part: str) -> dict[str, object]:
        # Most results first, then reading order; each with its parent's title, since it may sit anywhere in the library.
        def top(table: Mapping[str, Mapping[str, set[str]]]) -> list[list[object]]:
            rows = sorted(table.get(part, {}).items(), key=lambda row: (-len(row[1]), first[row[0]], row[0]))
            return [[other, title[other], title[part_parent[other]] if part_parent[other] != root else None, len(results)]
                    for other, results in rows[:TOP_LINKS]]
        return {"uses": top(uses), "uses_total": len(uses.get(part, ())),
                "used_by": top(used_by), "used_by_total": len(used_by.get(part, ()))}

    # Every aggregated link joins two siblings, so each part's links among its children are filed once under it.
    among: dict[str, list[list[object]]] = defaultdict(list)
    for (user, used), weights in sorted(pair.items()):
        among[part_parent[user]].append([user, used, *_link_weights(user, used, weights)])

    def result_row(result: str) -> dict[str, object]:
        record = by_id[result]
        row: dict[str, object] = {"id": result, "title": record.get("title"), "status": record.get("status")}
        for key in ("caption", "lean", "summary", "reading_title", "route"):
            if record.get(key):
                row[key] = record[key]
        if result in facet:
            row["facet"] = facet[result]
        return row

    owned: dict[str, list[str]] = defaultdict(list)
    for result, at in home.items():
        owned[at].append(result)
    files: dict[str, object] = {}
    for part in part_parent:
        own = sorted(owned.get(part, ()), key=order.__getitem__)
        body: dict[str, object] = {
            "part": summary(part),
            "path": [[step, title[step]] for step in chain(part)[::-1]],
            "children": [summary(child) for child in kids.get(part, ())],
            "edges": among.get(part, []),
            "links": links(part),
        }
        if own or len(inside.get(part, ())) <= LEAF_RESULTS and not kids.get(part):
            outside: dict[str, list[object]] = {}
            informal_here = [[user, used] for user, used in informal_links if part in (home[user], home[used])]
            ends = [(user, used) for user, used, *_weights in boundary.get(part, ())] + [
                (user, used) for user, used in informal_here if home[user] != home[used]]
            for user, used in ends:
                other = str(used if home[str(user)] == part else user)
                # The other end's parts, outermost first, so the map can draw to whatever level is open.
                outside[other] = [other, by_id[other].get("title"), chains[other][::-1]]
            body["results"] = [result_row(result) for result in own]
            body["result_edges"] = internal.get(part, [])
            body["boundary_edges"] = boundary.get(part, [])
            if informal_here:
                body["informal_edges"] = informal_here
            body["outside"] = sorted(outside.values(), key=lambda row: str(row[0]))
        shard = files.setdefault(f"parts/{part_file(part)}", {"schema": SCHEMA, "parts": {}})
        shard["parts"][part] = body  # type: ignore[index]

    regions = kids.get(root, [])
    part_ids = sorted(part_parent)
    position = {part: index for index, part in enumerate(part_ids)}
    # Each link between two results is a row of the part holding one of them, with its code unless it is planned.
    coded = any(len(row) > 4 for rows in (*internal.values(), *boundary.values()) for row in rows)
    files["index.json"] = {
        "schema": SCHEMA, "title": title[root], "results": len(home),
        "status": dict(sorted(Counter(str(by_id[result].get("status")) for result in home).items())),
        **({"fully_proved": sum(by_id[result].get("fully_proved") is True for result in home)} if counted else {}),
        "regions": [summary(region) for region in regions], "region_edges": among.get(root, []),
        "facets": sorted(set(facet.values())),
        **({"origins": list(ORIGINS)} if coded else {}),
    }
    if not tracks_lean:
        files["index.json"]["tracks_lean"] = False
    # relations.json goes by search.json's rows, so both carry a digest of the result ids in row order: the map draws a
    # local graph only from two files of one build.
    rows_sha256 = hashlib.sha256("\n".join(sorted(home)).encode("utf-8")).hexdigest()
    files["search.json"] = {
        "schema": SCHEMA, "rows_sha256": rows_sha256,
        # Each part with its parent's position (-1 under the root), so search can rebuild any path.
        "parts": [[part, title[part], part_file(part), position.get(part_parent[part], -1)] for part in part_ids],
        # Title, Lean name, the result's own part, and its id: a string relative to that part when it extends it,
        # otherwise the whole id in a list, so the two never read alike.
        "rows": [
            [by_id[result].get("title"), by_id[result].get("lean") or "", position[at],
             result[len(at) + 1:] if result.startswith(at + "/") else [result]]
            for result, at in sorted(home.items())
        ],
    }
    if old_addresses and (old_addresses.get("folders") or old_addresses.get("pages")):
        files["search.json"]["moved"] = {
            kind: {str(old): str(new) for old, new in sorted((old_addresses.get(kind) or {}).items())}
            for kind in ("folders", "pages")
        }
    # A result's local graph reads its whole ancestry, so every relation ships in one file: each result is its row in
    # search.json, and each status a code, so the file costs a few bytes a relation.
    row_of = {result: index for index, result in enumerate(sorted(home))}
    statuses = sorted({str(by_id[result].get("status")) for result in row_of})
    code = {status: index for index, status in enumerate(statuses)}
    in_statement: list[set[int]] = [set() for _ in row_of]
    in_proof: list[set[int]] = [set() for _ in row_of]
    for user, used, statement, proof in relations:
        if user in row_of and used in row_of and user != used:
            (in_proof if proof and not statement else in_statement)[row_of[user]].add(row_of[used])
    files["relations.json"] = {
        "schema": SCHEMA, "rows_sha256": rows_sha256,
        "statuses": statuses, "status": [code[str(by_id[result].get("status"))] for result in row_of],
        # Per row, the rows it uses in its statement, and those it uses only in its proof.
        "uses": [sorted(rows) for rows in in_statement],
        "proof": [sorted(rows - in_statement[index]) for index, rows in enumerate(in_proof)],
    }
    if informal_links:
        # Per row, the rows it informally uses. The local graph walks only uses and proof, so these move no card.
        in_informal: list[list[int]] = [[] for _ in row_of]
        for user, used in informal_links:
            in_informal[row_of[user]].append(row_of[used])
        files["relations.json"]["informal"] = [sorted(rows) for rows in in_informal]
    if not tracks_lean:
        # Cards name their kind instead of their status, in the local graph too: a code per row.
        caption = {result: str(by_id[result].get("caption") or "") for result in row_of}
        captions = sorted(set(caption.values()))
        files["relations.json"]["captions"] = captions
        files["relations.json"]["caption"] = [captions.index(caption[result]) for result in row_of]
    return files


def _link_weights(user: str, used: str, weights: Sequence[int]) -> list[int]:
    """A link's statement and proof totals, then its statement and proof counts for each origin after planned, less
    the trailing pairs that are zero. Planned is what the other origins leave of the totals, so they may not take more.
    """
    for side, kind in enumerate(("statement", "proof")):
        if sum(weights[side + 2::2]) > weights[side]:
            raise ValueError(f"the link from {user} to {used} has more {kind} links by origin than in all")
    end = len(weights)
    while end > 2 and not weights[end - 2] and not weights[end - 1]:
        end -= 2
    return list(weights[:end])


def _group_wide_parts(part_parent: dict[str, str], title: dict[str, str], inside: Mapping[str, Sequence[str]],
                      pair: Mapping[tuple[str, str], Sequence[int]], synthetic: set[str], first: Mapping[str, int],
                      fresh: Callable[[str], str]) -> list[tuple[str, int]]:
    """Nest the children of any part wider than GROUP_LIMIT in generated groups, in place, so no level is wider, and
    return each such part with how many children it had.

    Children that link to each other form one community (a weak component of the sibling links). Children that link to
    no sibling share one group. A level with more communities than fit keeps the largest and nests the rest in one
    more group. A group with more members than fit splits into runs: a community's breadth first along its links,
    which keeps linked topics together, and the standalone ones in reading order (``first`` is each part's reading
    position). A group has no name of its own: build_project_map titles each by its parent and its place among the
    groups there. Each level's groups are numbered in order, so each gets a stable id under its parent; ``fresh``
    reserves it.
    """
    kids: dict[str, list[str]] = defaultdict(list)
    for part, parent in part_parent.items():
        kids[parent].append(part)
    # Every aggregated link joins two siblings, so one table serves every parent.
    neighbours: dict[str, set[str]] = defaultdict(set)
    for user, used in pair:
        neighbours[user].add(used)
        neighbours[used].add(user)

    def reading(part: str) -> tuple[int, str]:
        return first[part], part

    def members(tree: _Tree) -> list[str]:
        return [tree] if isinstance(tree, str) else [part for inner in tree for part in members(inner)]

    def weight(tree: _Tree) -> int:
        return sum(len(inside.get(part, ())) for part in members(tree))

    def fit(trees: Sequence[_Tree]) -> list[_Tree]:
        # Consecutive runs of nearly equal length, as few as fit, nested again while they are still too many.
        out = list(trees)
        while len(out) > GROUP_LIMIT:
            count = -(-len(out) // GROUP_LIMIT)
            out = [out[len(out) * k // count:len(out) * (k + 1) // count] for k in range(count)]
        return out

    def crowd(communities: list[_Tree], room: int) -> list[_Tree]:
        # The largest communities keep their places; the rest share one group, which crowds its own in turn.
        if len(communities) <= room:
            return communities
        stay = set(sorted(range(len(communities)), key=lambda i: (-weight(communities[i]), i))[:room - 1])
        rest = [tree for i, tree in enumerate(communities) if i not in stay]
        return [tree for i, tree in enumerate(communities) if i in stay] + [crowd(rest, GROUP_LIMIT)]

    def attach(parent: str, trees: Sequence[_Tree]) -> None:
        for number, tree in enumerate(trees, start=1):
            if isinstance(tree, str):
                part_parent[tree] = parent
                continue
            group_id = fresh(f"{parent}/~{number}")
            title[group_id], part_parent[group_id] = title[parent], parent
            synthetic.add(group_id)
            attach(group_id, tree)

    wide: list[tuple[str, int]] = []
    for parent, children in sorted(kids.items()):
        if len(children) <= GROUP_LIMIT:
            continue
        seen: set[str] = set()
        communities: list[_Tree] = []
        loners: list[str] = []
        for start in sorted(children, key=reading):
            if start in seen:
                continue
            seen.add(start)
            component = [start]
            for at in component:  # breadth first: the list grows as it is read
                for other in sorted(neighbours.get(at, ()), key=reading):
                    if other not in seen:
                        seen.add(other)
                        component.append(other)
            if len(component) > 1:
                communities.append(fit(component))
            else:
                loners.append(start)
        level = crowd(communities, GROUP_LIMIT - (1 if loners else 0))
        # Topics that link to no sibling stay together, in reading order: grouping them by size would invent a structure.
        if loners:
            level.append(fit(loners))
        only = level[0]
        if len(level) == 1 and not isinstance(only, str):
            level = only  # a single group would only repeat its parent, so what it holds takes its place
        attach(parent, level)
        wide.append((parent, len(children)))
    return wide


def write_project_map(directory: Path, files: Mapping[str, object]) -> tuple[Path, ...]:
    """Write ``files`` under ``directory`` as compact UTF-8 JSON, returning the paths written."""
    written: list[Path] = []
    for relative, payload in sorted(files.items()):
        path = directory / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
        written.append(path)
    return tuple(written)


def records_from_view(view: object, metadata: Mapping[str, Mapping[str, object]]) -> tuple[list[dict[str, object]], list[Relation]]:
    """The map's records and (user, used) relations from the publisher's complete view and its index metadata."""
    records: list[dict[str, object]] = []
    for node in view.nodes:  # type: ignore[attr-defined]
        # project-map.js reads a title through plain(), which resolves only the \\, \` and \$ escapes and may read
        # any other backtick or dollar as code or a formula, so a title shown as its page shows it escapes those three.
        shown = site_index._shown_title(node.title)
        title = node.title if shown == node.title else re.sub(r"([\\`$])", r"\\\1", shown)
        record: dict[str, object] = {"id": node.id, "kind": node.kind, "title": title, "status": site_index._display_status(node)}
        if node.lean:
            record["lean"] = node.lean
        if node.summary:
            record["summary"] = site_index._summary_led_by(node.summary, node.title, title)
        # The book's caption, such as "Theorem" or "Definition"; the map calls anything without one a result.
        if node.declaration or node.catalog == "module":
            record["caption"] = site_index._declaration_label(node)
        label = site_index._reading_label(node.title)
        if label is not None:
            record["reading_title"] = label
        for key in ("parent", "navigation", "area", "route", "result"):
            value = metadata.get(node.id, {}).get(key)
            if value is not None:
                record[key] = value
        # Each part counts its results fully proved, which a status alone cannot say: a Mathlib restatement is fully
        # proved only once everything it rests on is.
        if record.get("result") is True:
            record["fully_proved"] = node.complete
        records.append(record)
    # Without a roadmap contents page the view has no single root; the map gets one titled like the view.
    roots = [record for record in records if record.get("parent") in (None, "")]
    if len(roots) != 1:
        root = _ROOT
        while any(record["id"] == root for record in records):
            root += "~"
        for record in roots:
            record["parent"] = root
        records.insert(0, {"id": root, "kind": "scope", "title": str(getattr(view, "title", "") or "Roadmap"), "parent": None, "result": False})
    # A view edge runs from the dependency to the result that uses it.
    relations = [(edge.target, edge.source, edge.statement_count, edge.proof_count) for edge in view.edges]  # type: ignore[attr-defined]
    return records, relations


_PAGE = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} · map</title>
<link rel="stylesheet" href="{style}">
<script defer src="{mathjax}"></script>
<script defer src="{script}"></script>
</head>
<body class="pm-page">
<div data-project-map data-map="{map_base}" data-routes="{routes}" data-home="{home}">
<noscript><p>The map needs JavaScript. <a href="{home}">Read the book</a> instead.</p></noscript>
</div>
</body>
</html>
"""


def render_page(*, title: str, map_base: str, routes: str, home: str, script: str, style: str, mathjax: str) -> str:
    """The standalone map page; every argument is a link relative to the page."""
    import html as _html

    values = {key: _html.escape(value, quote=True) for key, value in
              {"title": title, "map_base": map_base, "routes": routes, "home": home, "script": script, "style": style, "mathjax": mathjax}.items()}
    return _PAGE.format(**values)
