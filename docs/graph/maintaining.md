# Maintaining the graph

## The declarations sync

`scripts/graph/sync_wiki.py declarations` gives each documented declaration that has
no page one, from its docstring, with its annotation row and its item on its
folder page, and records docstring digests in `scripts/wiki-sync.json`, the
reviewed baseline. It keeps existing page prose.

A Lean pull request runs no sync: the next [graph-sync
batch](#graph-sync-batches) runs it over all the Lean merged since the last one
([Lean pull requests and graph pull
requests](../contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
A graph pull request that changes the Lean, such as an expansion that adds
wanted statements, runs the sync scoped to its own changes and commits what it
writes:

```sh
python scripts/graph/sync_wiki.py declarations --base "$(git merge-base origin/main HEAD)"
```

Its own declarations are those its Lean adds, documents, makes public or
undeprecates. The scoped run writes pages, rows and digests for those only,
updates the digests of declarations whose docstring it edits, drops those of
declarations it removes, and lists the pages whose declaration's docstring the
pull request edits or removes, and the pages of rows taken from a docstring that
it re-points, adds, newly marks so, or moves with an edit, whose text is not
what the docstring gives, to check. It leaves `graph/atlas.json` and
`graph/coverage/README.md` to the full run.

The sync writes nothing when it finds an error, and names it. For a link to a
declaration the Lean no longer has, relink the row to the declaration's
successor, keeping its article id, or, in a graph pull request, remove the link
and keep the page as a planned page ([Writing pages](rules.md#writing-pages)). A
Lean pull request leaves a page whose declaration goes with no successor to a
graph pull request ([Say how a pull request touches the
graph](../contributing/working.md#say-how-a-pull-request-touches-the-graph)).

With `--check`, the run writes nothing: it says whether the pull request is in
step, exiting 1 with the command that fixes it when it is not, and lists the
pages whose docstring changed. `--report FILE` also writes the findings as JSON.
The `graph sync` check runs it on every pull request and merge group and only
reports ([GitHub Actions and
publication](../infra/website.md#github-actions-and-publication)). Of a Lean
pull request or a merge group it asks only for fixes to errors: missing pages,
digests and part lists are the next batch's.

After an upstream merge, a maintainer runs the sync over the whole project:

```sh
python scripts/graph/sync_wiki.py declarations
```

Review what it adds and commit only the editorial and source changes. It also
writes the pages of declarations a batch withheld for a planned page still
waiting for an editor ([Graph-sync batches](#graph-sync-batches)): link those
pages first, or leave out what it writes for them. It refreshes the area catalog
and coverage metadata, and reports removed declarations, whose pages stay as
unlinked pages until an editor resolves them, and changed docstrings. On a
folder page it cannot edit safely, it appends the new item, or leaves the page
alone, and reports it for an editor to place. It never puts a new page in a card
([Identity and membership](cards.md#identity-and-membership)).

A folder page takes its sibling folders' navigation.

Changing AutoformBot is a reviewed change to `autoform/` whose tests pass: the
required check `repository integrity` runs them on the pull requests that
change it.

### Held declarations

An annotation holds its declaration back when the declaration is false, vacuous
or otherwise does not state the page, or is private. The row then has no
`object` and records under `org.atlas-wiki`:

```json
"held": {"declaration": "<Lean name>", "reason": "<reason>", "issue": <number>}
```

`reason` is one of false, vacuous, unsatisfiable, mis-specified, module-private
or private by design; with several problems, the one in the statement. `issue`
is the issue, or list of issues, that tracks the Lean fix; a declaration private
by design has none, and its marker goes once the declaration is public. A held
declaration gets no page, and no other row may link or hold it. Relink the page
once every listed issue is fixed and the declaration states what the page does:
restore its `object` and remove `held`.

### Duplicates

When Lean states a page's result in several declarations, the row credits one
and lists the others under `org.atlas-wiki` as
`"duplicates": ["<Lean name>", ...]`. A duplicate gets no page and no credit; a
use of it counts as a use of the page's declaration
(`scripts/graph/extract_v2_lean_dependencies.py` gives the details). Only a row whose
own `object` credits a declaration of this project lists duplicates; each name
appears once, is not the row's own declaration, and no other row links, holds or
lists it. When a Lean change deletes or renames a duplicate or the page's
declaration, the extraction warns and `declarations` and `lean-facts` list the
stale entry: drop it, or relink the page, keeping the row's article id.

## Graph-sync batches

A graph-sync batch is one pull request that brings the graph in step with all
the Lean merged into `main` since the last batch. One batch is open at a time,
made on a fresh `main` every one or two hours, so `main`'s graph trails its Lean
by about one batch plus its review and landing time. The website builds from
`main` every six hours.

### Making a batch

```sh
git fetch https://github.com/facebookresearch/atlas-lean.git main
git switch --detach FETCH_HEAD
python3 scripts/graph/graph_batch.py make --body ../batch.md
```

`make` needs a clean checkout, Autoform and the website's Markdown installed
([Local environment and
tests](../infra/website.md#local-environment-and-tests)), and `gh` logged in to
read the merged pull requests' descriptions (or `--bodies FILE`, the same as
JSON). Write the description outside the checkout: a file left in it stops the
next `make`. A batch starts where the last merged batch ended, the commit in its
`Graph-sync-through:` trailer (`python3 scripts/graph/graph_batch.py base` prints it).
The first batch gives `--base`; a later one may give an earlier base, never a
later one, which would skip Lean.

`make` then:

1. places each module no placement covers: as a merged pull request's `Place:`
   line asks, else where the module whose declarations it took is placed; a
   module it cannot place lands in its subject's `not-yet-classified/` folder;
2. drops the placement of each module that no longer exists;
3. links the planned pages named on `Graph:` lines where it can tell which
   declaration states each ([below](#linking-planned-pages));
4. runs the scoped sync over every Lean change since the base, withholding the
   pages of declarations that may state a page it could not link;
5. commits it all as one commit on top of `main`, with `Graph-sync-base:`,
   `Graph-sync-through:` and any `Graph-sync-release:`, `Graph-sync-held:` and
   `Graph-sync-withheld:` trailers, and checks the commit as `verify` does.

It reads `Place:` and `Graph:` lines only as [Lean and graph pull requests in
detail](../contributing/graph-in-pull-requests.md) says, and notes each line it
leaves out.

When the sync stops, nothing is committed. If it stops on something `main`
carries, such as a `held` marker naming a renamed declaration, fix `main` first
in a graph pull request. If a page the batch writes has a math span the website
would not render, `make` stops (an unpaired delimiter) or warns (a span that
opens or closes on a space, such as `$G = $`) and names the declaration whose
docstring it comes from: fix that docstring on `main` in a Lean pull request,
then make the batch. If the check after the commit fails,
`git reset --hard HEAD^` takes the commit away.

### Linking planned pages

A merged pull request's candidates for a planned page its `Graph:` line names
are the documented declarations its merge adds, documents, makes public or
undeprecates whose sort fits the kind the page records (a theorem or lemma for
`theorem` or `lemma`, a definition otherwise). The batch links the page when
exactly one pull request names it and exactly one of that pull request's
candidates lies in the page's module or topic. It never links a node still to
expand ([Expanding a node](rules.md#expanding-a-node)), a held page, a page that
records no kind or the kind `instance`, a page whose own `## Depends on` or
`## Proof depends on` links any page, a page its folder page does not list, or a
page whose row holds more than its subject, id, kind, counterparts and seed; the
description says why it left each page. Linking writes what an editor would
([Writing pages](rules.md#writing-pages)): the row gets the Lean link and loses
its kind and counterparts; the page keeps its id and text and loses its own
dependency sections.

When the batch cannot tell, it links nothing and withholds the candidates' pages
(the sync's `--withhold`, which records their digests). The batch's description
lists the page and those declarations for an editor, and `verify` prints them
all. The editor links the page to the declaration that states it in a graph pull
request; a later batch with `--base` set to the base of the batch that withheld
them then gives the others their pages. The same holds when a candidate was
renamed by a later pull request: the batch also withholds what replaced it. If
none of the withheld declarations states the page, a graph pull request runs
`python3 scripts/graph/sync_wiki.py declarations --base <that base>` and keeps only
what it writes for them.

### Splits, held pages and withheld declarations

When an editor splits a page left for an editor, its dependents may need pages
for some of the declarations withheld for it.
`make --release AF@PR:STATING=DECL[,DECL...]` gives them: `AF` is the page's
article id, `PR` the open pull request that narrows the page and links it,
`STATING` the declaration that pull request links the page to (still withheld),
and each `DECL` a withheld declaration that gets its page anyway. The split pull
request targets `main` and is open and approved before the batch merges: `make`
cannot see reviews, so confirm it. After the batch merges, refresh the split
pull request with `main` merged in and approve it again before it lands.
`make` warns, and the description says, when that refresh would conflict.

`make --held FILE` takes a hold list: one article id a line, with `#` comments.
A held planned page is never linked; its candidates are withheld. The held file
lists the ids in the hold sections of the descriptions of pull requests #10721,
#15402, #10955 and #11008, read when the batch is made. Once an id leaves its
list, later batches treat its page by the usual rules.

`make --withhold FILE` gives some declarations no page yet, one Lean name a
line, with `#` comments. A later batch with `--base` set to this one's base
gives them their pages once nothing withholds them.

`verify` reads releases, held pages and withheld declarations from the batch's
trailers alone.

### The description

The description has `Graph: batch` and names no issue ([Graph
PRs](../contributing/working.md#graph-prs)); `--body FILE` writes it. It lists
the placements and where each comes from, the placements dropped, the pages
linked, the pages left for an editor with why and what is withheld, what `make`
could not follow, the sync's items for an editor, and the folders past
`autoform audit`'s `overfull-container` limit (24 pages, 120 for a
`navigation: module` page, 64 for the subject index), which an editor regroups
in a graph pull request, and the levels of the project map with more than 30
parts directly below them, counted as `autoform audit`'s `map-overwide`
warning counts them, which the map shows in generated groups and an editor
nests. The new modules it leaves unplaced, in their subjects'
`not-yet-classified/` folders, an editor places with `regroup_folder.py place`.
At 58,000 bytes or more, lists shorten one at a time
(GitHub takes at most 65,536 characters), and `verify` prints them in full; if
it still does not fit, `make` stops: make the batch on an earlier commit of
`main` and leave the rest to the next one. Push the commit to a branch of its
own and open the pull request with that description.

### Reviewing a batch

The batch's reviewer runs `verify` on the exact head from an up-to-date `main`
(it refuses to run from the batch itself):

```sh
git fetch https://github.com/facebookresearch/atlas-lean.git main refs/pull/<number>/head
git switch --detach FETCH_HEAD
python3 scripts/graph/graph_batch.py verify <head commit>
```

`verify` checks that the commit is exactly what `make` writes and, from a newer
`main`, that it still merges. Read what it prints, not the description, which
anyone can edit:

- **Pages to check:** compare each page with its declaration's new docstring,
  and open a page-problem issue for one that no longer matches; no later sync
  reports it again.
- **Linked pages:** compare each with its declaration as for any linked page
  ([Writing pages](rules.md#writing-pages)), starting with the two kinds the
  output gives. A link to a declaration that does not state the page is a
  finding: close the batch and, before the next one, fix `main` in a graph pull
  request (link the page to the right declaration, or give the declaration its
  page). A page that states the declaration's result but needs restating is a
  page-problem issue, not a reason to close.
- **Releases:** check that the declaration a release names is the one the split
  pull request's diff links the page to, and that the diff credits none of the
  released declarations. Otherwise close the batch and make it again with the
  release corrected.

A batch changes only by a refresh or trailing merges (below). When `verify` from
an up-to-date `main` fails, close it and make the next one from a fresh `main`:
nothing is lost. If a merged batch is reverted, make the next one with `--base`
set to the reverted batch's base.

### Refreshing a batch

A later pull request that writes a digest or placement beside the batch's makes
it conflict in `scripts/wiki-sync.json` or `scripts/taxonomy.json`. When those
are the only conflicts, run from an up-to-date `main`:

```sh
python3 scripts/graph/graph_batch.py refresh <head> --keys-file replies.md
```

It commits a merge of `main` into the pull request's head and prints a
description of what it took from `main`; `--keys-file` writes the comment that
names those declarations (`replies-2.md` and on when one is not enough). If it
refuses because of a conflict in another file, make a new batch. Push the
refresh as written, a fast-forward with no force, and post the comment; an
edited refresh message is refused. The push dismisses approvals: the reviewer
runs a full `verify` of the batch once, then
`verify <head> --refresh-of <batch full commit>` on each refreshed head, and a
code owner approves the new head.

A merged head whose subject is a refresh's or a trailing merge's but that fails
its check, or that carries `Graph-sync-` trailers but is no batch, refresh or
trailing merge, stops `base`, `make` and `verify` until a reviewed pull request
adds its full commit name, a space and the reason to the code-owned
`scripts/graph-batch-resolved.txt`.

The tool needs git 2.43 or later. It refuses a configured merge driver that a
merge would use, and a line in `$GIT_DIR/info/attributes` that is neither blank
nor a comment: verify from a clone whose `info/attributes` has none.

### Trailing merges

A batch's pull request may instead trail `main` by hand (a batch from before
the move to graph/ is refreshed instead: a trailing merge across the move is
refused). Each trailing merge merges a later commit of `main`'s first-parent
history into the head (the batch or the trailing merge before, never a
refresh). Its first line is
`Merge main at <12 hex> into the graph-sync batch <12 hex>`, and its message
ends with the batch commit's `Graph-sync-` trailers, byte for byte. Files git
merges cleanly stay exactly as merged. Only folder pages, links files,
`scripts/taxonomy.json` and `scripts/wiki-sync.json` may be resolved by hand, as
the exact three-way merge of both sides, keeping their parents' mode: the JSON
files as `refresh` writes them, links rows by article id, and a folder page's
entries (its non-blank lines) as the merge base's, plus what either side added
and minus what either removed. A key, row or entry the two sides changed
differently, or a folder page one side reorders, cannot be resolved: make a new
batch. `base`, `make` and `verify` re-check each trailing merge; `verify`
refuses a trailing head.

Before a trailing head lands, simulate its landing and check it:

```sh
tree=$(git merge-tree --write-tree origin/main <head>)
commit=$(git commit-tree "$tree" -p origin/main -p <head> -m 'Merge pull request #N from …')
python3 scripts/graph/graph_batch.py base "$commit"
```

`git merge-tree` must exit 0 (else add a trailing merge or make a new batch; a
batch from before the move to graph/ is refreshed instead: a trailing merge
across the move is refused), and `base` must print the batch. Re-run whenever
`main` moves; a code owner then certifies the head. A batch lands with a merge
commit, never squashed or rebased.

### Merged-PR lists

`make` and `verify` find the merged pull requests from the
`Merge pull request #N from …` merges on `main`'s first-parent history.
Until 10 December 2026 the maintainers' batches merged pull requests within a
merge of integrated trees (`Merge tree N into main`); since then each merge
is a commit of its own on that history
([The push](../infra/merging.md#the-push)). For a range with a maintainers'
batch, or with a squash, give both commands `--merged merged.json`, written
from git by:

```sh
python3 scripts/landing/merged_list.py <base> <head>
```

Both refuse a list that is not exactly what git gives. `verify` takes the list
`make` took, and both then need `--bodies`, with an entry and its rendered
`html` for every pull request the range merged. An entry whose `author_route`
marks its description withheld has an empty body, and its `Place:` and `Graph:`
lines count for nothing.

## Mathlib-credited pages

A page may state a Mathlib declaration instead of an ATLAS one when the graph
needs a result or concept only Mathlib proves: for a card, as a prerequisite of
a planned page, or, formerly, as an entry of a reviewed mathgraph manifest
([Pages imported from mathgraph](#pages-imported-from-mathgraph)). Its row, in its subject's links
file ([Placing pages](rules.md#placing-pages)), names Mathlib's repository in
its Lean link and sets Autoform's `mathlib` flag:

```json
{"subject": [{"type": "generic", "uri": "../roadmap/<folder>/<page>.md"}], "id": "af_...",
 "object": [{"type": "lean", "uri": "https://github.com/leanprover-community/mathlib4",
             "location": {"declaration": "<Mathlib name>", "module": "<Mathlib module>"}}],
 "extensions": {"org.autoform": {"mathlib": true}}}
```

Autoform shows it as in Mathlib and it is never a task. Its page states what the
declaration states ([Writing pages](rules.md#writing-pages)) and commits no
dependency section ([What the tools own](rules.md#what-the-tools-own)).

- The `mathlib` flag is what credits Mathlib: a Mathlib link without it is a
  reference. A flagged row names exactly one Mathlib declaration and none of
  this project.
- Rows are read as Autoform reads them, over the links folder's defaults: a link
  with no `uri` is a Lean link to this project, and one with a `uri` but no
  `type` is no Lean link. A page's own declaration is its Lean link to this
  project with role `states`, or its only such link when none has a role. Other
  links are references, except that a Lean link to another repository with role
  `states` says the page is stated elsewhere, and the page then credits none of
  this project's declarations.
- A page has one row, a row names a page that exists, a folder page's row
  credits nothing and has no `kind` or `status`, and a declaration has one page.
  The build stops otherwise.

The build lists the credited declarations (`sync_wiki.py mathlib-names`) and
records in a registry (`extract_v2_lean_dependencies.py --registry`) which of
them each page reaches; `lean-facts --registry` and the cards read it. The
`build the wiki` job makes the extraction and the registry in one run. A page
depends on such a declaration only where its statement or proof names it itself.
A credited name the build does not find in a Mathlib module, or that is a
declaration of this project, unlinks the page with a warning. A Mathlib bump
that moves a credited declaration to another module stops `lean-facts`, which
names the new module: the bump updates the row in the same change.

## Pages imported from mathgraph

`scripts/import_mathgraph.py`, now retired, added pages adapted from mathgraph,
Jack McCarthy's graph of textbook results, from a manifest reviewed row by row: planned pages, and
[Mathlib-credited pages](#mathlib-credited-pages). Such a row records its origin
under `org.atlas-wiki`, and a planned page also lists there each prerequisite
the import did not link:

```json
"seed": {"source": "mathgraph", "node": "<node id>", "revision": "<commit>"},
"pending": [{"key": "<mathgraph key>", "kind": "statement" | "proof", "reason": "<reason>"}]
```

A pending entry does not mean no page states it. A planned page with pending
entries is a [node still to expand](rules.md#nodes-still-to-expand): it carries
`not_ready`, and its `## Expansion` names the prerequisites a good expansion
links. A Mathlib-credited page has no pending entries, `not_ready` or
`## Expansion`.

The importer never edited a page it had imported. An editor who links a
prerequisite under `## Depends on` or `## Proof depends on` removes its pending
entry in the same change, and `## Expansion` and `not_ready` with the last one;
no tool makes or checks that edit. After the import a page is edited like any
other; `scripts/mathgraph-map.jsonl` keeps the digests of mathgraph's text.

### The map

`scripts/mathgraph-map.jsonl` records the pages imported, one line each, in the
order they were applied: the mathgraph key, node and revision, the page
written, its `pending` list and, for a Mathlib-credited page, its declaration,
module and Mathlib revision, with digests of the page's text and of
mathgraph's. Lines are never edited, removed or moved, so a later mathgraph
revision can still be compared. `scripts/graph/check_mathgraph_map.py` holds
the line schema and checks the map; Blueprint Pages runs it, with `--base` on
a pull request.
