# Importing mathgraph

`scripts/import_mathgraph.py`, now retired, added pages and their annotations
to the wiki from Jack McCarthy's mathgraph, a graph of textbook results with
statements, proof sketches, sources and prerequisites. It applied a manifest
reviewed row by row, in which each row authorised one page: a planned page,
which states a result and records its own prerequisites
([Writing pages](graph/rules.md#writing-pages)), or a page credited to one
Mathlib declaration
([Mathlib-credited pages](graph/maintaining.md#mathlib-credited-pages)). It never read
mathgraph itself: each manifest was built from it elsewhere, and reviewed,
before it was applied. The importer, its tests and the procedure for running it
have been removed. The pages it wrote are edited like any other;
an imported page that still lists prerequisites to link is completed as
[Pages imported from mathgraph](graph/maintaining.md#pages-imported-from-mathgraph)
says.

## Source

The pages are adapted from Jack McCarthy's mathgraph. Each one records where it
comes from in its annotation, under `org.atlas-wiki`, as
`"seed": {"source": "mathgraph", "node": "<node id>", "revision": "<commit>"}`,
not in its prose, and its line of the map records the same node and revision.
The map's lines name two mathgraph revisions:
`d263b19cf597f3586b7ef7b070c3d855f18cf5b8` (317 lines) and
`f835e7f523d19fe3e4e02bb5c77da957bc5205a1` (71 lines). The import's rules
asked every commit that added mathgraph's text to carry the trailer
`Co-authored-by: Jack McCarthy <Deicyde@users.noreply.github.com>`, and each
import PR's body to say that the pages are adapted from Jack McCarthy's
mathgraph at the revision the seeds name.

## The map

`scripts/mathgraph-map.jsonl` is a one-way record of the pages imported: one
line for each, in the order they were applied. A line holds the mathgraph key,
node and revision, the page written, the digests of the page's statement and
sketch and of mathgraph's statement, sketch, reference and outgoing edges, the
page's `pending` list and, for a Mathlib-credited page, its declaration and
module and the Mathlib revision lake-manifest.json pinned when it was imported.
Its digests of mathgraph's text are there so that what a later mathgraph
revision changed can still be told, which a page whose text was adapted does
not hide. A line keeps its snapshot when its page is edited later: lines are
never edited, removed or moved.

`scripts/graph/check_mathgraph_map.py` holds the schema of a line (`MAP_SCHEMA`) and
checks the map: every line valid and in the form the importer wrote it, and,
with `--base <commit>`, the map at that commit unchanged at its start and each
line appended since recording a page the same change adds, with its annotation
and its statement and sketch digests. Blueprint Pages runs it right after the
wiki tests, with the base commit as `--base` on a pull request. The map is a
graph file: the [graph rules](graph/rules.md) and
`docs/contributing/reviewing.md` list it with the graph paths, and
`.github/CODEOWNERS` gives it the owners of the wiki tooling.
