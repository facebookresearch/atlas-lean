# Maintaining the graph

## The declarations sync

`scripts/graph/sync_wiki.py declarations` gives each documented declaration that has
no page one, from its docstring, with its annotation row and its item on its
folder page. It keeps existing page prose, and never puts a new page in a card
([Identity and membership](cards.md#identity-and-membership)).

A Lean pull request runs no sync: the next
[graph-sync batch](#graph-sync-batches) runs it over all the Lean merged since
the last one. A graph pull request that changes the Lean, such as an expansion
that adds wanted statements, runs the sync scoped to its own changes and
commits what it writes:

```sh
python scripts/graph/sync_wiki.py declarations --base "$(git merge-base origin/main HEAD)"
```

The scoped run writes pages and rows only for the declarations its Lean adds,
documents, makes public or undeprecates, and lists the pages to check: those
whose declaration's docstring the changes edit or remove, and those whose text
is no longer what the docstring gives. It leaves `graph/atlas.json` and
`graph/coverage/README.md` to the full run.

The sync writes nothing when it finds an error, and names it
([Changed declarations](../contributing/graph-in-pull-requests.md#changed-declarations)
says how to fix a link left behind). With `--check` it writes nothing either:
it says whether the change is in step, exiting 1 with the command that fixes it
when it is not, and lists the pages whose docstring changed; `--report FILE`
writes the findings as JSON (schema `atlas-graph-sync/v1`, whose `digests`
field went with the docstring baseline; `changed` lists those pages). A Lean
pull request fixes only the errors it reports; missing pages are the batch's.

No GitHub check runs it on pull requests any more; the maintainers run it on
every integration before merging. Run
`python3 scripts/graph/sync_wiki.py declarations --base "$(git merge-base origin/main HEAD)" --check`
and
`python3 scripts/graph/check_pages.py --base "$(git merge-base origin/main HEAD)" --head HEAD`
yourself before asking for review.

## Held declarations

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

## Duplicates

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

## Mathlib-credited pages

A page may state a Mathlib declaration instead of an ATLAS one when the graph
needs a result or concept only Mathlib proves: for a card, or as a prerequisite
of a planned page. Its row, in its subject's links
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

The build records in a registry which credited declarations each page reaches
(`extract_v2_lean_dependencies.py --registry`, made with the extraction in the
`build the wiki` job); `lean-facts --registry` and the cards read it. A page
depends on such a declaration only where its statement or proof names it
itself. A credited name the build does not find in a Mathlib module, or that is
a declaration of this project, unlinks the page with a warning. A Mathlib bump
that moves a credited declaration to another module stops `lean-facts`, which
names the new module: the bump updates the row in the same change.

## Pages imported from mathgraph

Some planned pages and [Mathlib-credited pages](#mathlib-credited-pages) were
imported from mathgraph, Jack McCarthy's graph of textbook results. Such a row
records its origin under `org.atlas-wiki`, and a planned page also lists there
each prerequisite the import did not link:

```json
"seed": {"source": "mathgraph", "node": "<node id>", "revision": "<commit>"},
"pending": [{"key": "<mathgraph key>", "kind": "statement" | "proof", "reason": "<reason>"}]
```

A pending entry does not mean no page states it. A planned page with pending
entries is a [node still to expand](rules.md#nodes-still-to-expand): it carries
`not_ready`, and its `## Expansion` names the prerequisites a good expansion
links. An editor who links a prerequisite under `## Depends on` or
`## Proof depends on` removes its pending entry in the same change, and
`## Expansion` and `not_ready` with the last one; no tool makes or checks that
edit. A Mathlib-credited page has no pending entries, `not_ready` or
`## Expansion`.

### The map

`scripts/mathgraph-map.jsonl` records the imported pages, one line each, with
digests of the page's text and of mathgraph's, so that a later mathgraph
revision can still be compared. Its lines are never edited, removed or moved.
`scripts/graph/check_mathgraph_map.py` holds the line schema and checks the
map; the graph build runs it.

## Graph-sync batches

A graph-sync batch brings the graph in step with all the Lean merged into
`main` since the last one. It places each new module as a merged pull
request's `Place:` line asks (else beside the module whose declarations it
took, else in its subject's `not-yet-classified/` folder), links the planned
pages that `Graph:` lines name where it can tell which declaration states each,
and runs the scoped sync over the new Lean. A range whose Lean needs nothing
written, as one that only edits docstrings, makes no batch: the next batch
starts from the same commit and covers it. A Lean pull request steers it with
those lines
([Lean and graph pull requests in detail](../contributing/graph-in-pull-requests.md)).
An editor finishes in a graph pull request what a batch leaves: the pages it
could not link, the modules it could not place, and the folders it lists as
overfull.

Maintainers make batches with `scripts/graph/graph_batch.py` (`make`,
`verify`, `refresh`, `base`); its docstring gives the procedure, the trailers
and the hold list (`--held`) of planned pages a batch never links. A sync run
outside a batch, such as a cut's, writes no `Graph-sync-through:` trailer: a
`synced` line of `scripts/graph-batch-resolved.txt`, added in a reviewed pull
request, records the state of `main` it synced through, and the next batch
starts there. The tool reads that record from the checkout it runs in, which
must be a clean, up-to-date checkout of upstream `main`, never a branch.

On a `main` that merges pull requests other than with the merge queue's own
merges, `--merged` takes the list `scripts/landing/merged_list.py` writes. It
lists the merges history holds, not the changes that survive: a pull request
that a later commit reverted is still listed, as #31138, #31246, #32660 and
#34845 are in `e0bdd9c5..414712a7`, which the carry that landed them reverts.
Being listed does not show that a pull request's `Place:` and `Graph:` lines
still apply: a `withhold-pr` line of `scripts/graph-batch-resolved.txt`, added
in a reviewed pull request, withholds the description of one whose change stays
reverted, so that a batch applies none of its lines. After an
upstream merge, a maintainer runs the sync over the whole project
(`python scripts/graph/sync_wiki.py declarations`) and commits only the
editorial and source changes.

### Reviewing a batch

From an up-to-date `main`, run
`python3 scripts/graph/graph_batch.py verify <head commit>` and read what it
prints, not the description, which anyone can edit. Compare each page to check
with its declaration's new docstring (a page that no longer matches is a
page-problem issue), each linked page with its declaration
([Writing pages](rules.md#writing-pages)), and each release with the split pull
request it names.
