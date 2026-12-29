# Maintaining the graph

Each page of the ATLAS graph states a mathematical result and links the Lean declaration
that states it, once there is one. When the Lean changes, the graph has to follow. This
guide shows how to sync the two, what to record when a declaration is wrong, repeated or in
Mathlib, and how to check or repair merges of the graph's data files.

## The declarations sync

`scripts/graph/sync_wiki.py declarations` adds docstring-based pages,
annotation rows and folder-page items for documented declarations lacking pages,
keeping existing prose and never placing pages in a
[card](cards.md#identity-and-membership).

In a Lean PR, run it only with `--check`, which writes nothing
([Handing it in](../contributing/working.md#handing-it-in)), and fix only the errors it
reports: missing pages belong to the next [graph-sync batch](#graph-sync-batches).
Maintainers run `--check` on every integration before merging.

A [graph PR](../contributing/working.md#lean-pull-requests-and-graph-pull-requests) that
changes Lean also runs the sync itself, scoped to those changes, and commits what it writes:

```sh
python scripts/graph/sync_wiki.py declarations --base "$(git merge-base origin/main HEAD)"
```

Scoped runs write pages/rows only for declarations added, documented, made
public or undeprecated since `--base`, list pages whose declaration's docstring
was edited or removed and pages whose text no longer matches its docstring,
and leave `graph/atlas.json` and `graph/coverage/README.md` to full
runs (see `sync_wiki.py` docstring). On errors it writes nothing
([Changed declarations](../contributing/working.md#changed-declarations)).

## Held declarations

An annotation holds its declaration back when the declaration is false,
vacuous or otherwise does not state the page, or is private. The row then has
no `object` and records under `org.atlas-wiki`:

```json
"held": {"declaration": "<Lean name>", "reason": "<reason>", "issue": <number>}
```

`reason` is one of false, vacuous, unsatisfiable, mis-specified,
module-private or private by design; with several problems, the one in the
statement. `issue` is the issue, or list of issues, that tracks the Lean fix; a
declaration private by design has none, and its marker goes once the
declaration is public.

Keep the page and its row: the held declaration gets no page of its own, and no other row
may link or hold it. Relink the page once every listed issue is fixed and the declaration
states what the page does: restore its `object` and remove `held`.

## Duplicates

When Lean states a page's result in several declarations, the row credits one
and lists the others under `org.atlas-wiki` as
`"duplicates": ["<Lean name>", ...]`. A duplicate gets no page and no credit; a
use of it counts as a use of the page's declaration
(`scripts/graph/extract_v2_lean_dependencies.py` gives the details). Only a row
whose own `object` credits a declaration of this project lists duplicates; each
name appears once, is not the row's own declaration, and no other row links,
holds or lists it. When a Lean change deletes or renames a duplicate or the
page's declaration, the extraction warns and `declarations` and `lean-facts`
list the stale entry: drop it, or relink the page, keeping the row's article
id.

## Mathlib-credited pages

A page may credit a Mathlib-only result or concept needed for a card or as a
planned page's prerequisite. In [its row](data.md#the-data-files), name
Mathlib's repository in the Lean link and set Autoform's `mathlib` flag:

```json
{"subject": [{"type": "generic", "uri": "../../roadmap/<folder>/<page>.md"}], "id": "af_...",
 "object": [{"type": "lean", "uri": "https://github.com/leanprover-community/mathlib4",
             "location": {"declaration": "<Mathlib name>", "module": "<Mathlib module>"}}],
 "extensions": {"org.autoform": {"mathlib": true}}}
```

Autoform shows it as in Mathlib and never as a task; its page follows
[Writing pages](pages.md#writing-pages) and commits no dependency section
([What the tools own](data.md#what-the-tools-own)).

- `mathlib: true` is required to credit Mathlib (without it, a Mathlib link is
  only a reference); a flagged row names exactly one Mathlib declaration and no
  ATLAS declaration.
- Apply the links-folder defaults: a link without `uri` is a Lean link to
  ATLAS; one with `uri` but no `type` is not a Lean link. The page credits its
  ATLAS Lean link with role `states`, or its sole ATLAS Lean link if none has
  a role. Other links are references; a foreign Lean link with role `states`
  means the page credits no ATLAS declaration.
- Each page has one row, each row names an existing page, and each credited declaration has
  exactly one page. Folder rows credit nothing and have no `kind` or `status`.
  The build stops on violations.

`build the wiki` records a Mathlib registry; a page depends on a credited
Mathlib declaration only where its own statement or proof names it directly.
Missing or ATLAS-owned credited names unlink with a warning. If a Mathlib bump
moves a credited declaration to another module, `lean-facts` stops and reports
the new module. Update the row in the same bump.

## Pages imported from mathgraph

Some planned and [Mathlib-credited pages](#mathlib-credited-pages) were
imported from mathgraph, Jack McCarthy's graph of textbook results. Such a row
records its origin under `org.atlas-wiki`, and a planned page also lists there
each prerequisite the import did not link:

```json
"seed": {"source": "mathgraph", "node": "<node id>", "revision": "<commit>"},
"pending": [{"key": "<mathgraph key>", "kind": "statement" | "proof", "reason": "<reason>"}]
```

A `pending` entry does not mean no page states it. Planned pages with `pending`
entries are [nodes still to expand](pages.md#nodes-still-to-expand): mark them
`not_ready` and name the prerequisites a good expansion links in `## Expansion`.
Complete them in place: when linking a prerequisite under
`## Depends on` or `## Proof depends on`, remove its `pending` entry in the same
change—and `## Expansion` and `not_ready` with the last one (unchecked by
tools). Mathlib-credited pages carry no `pending`, `not_ready` or
`## Expansion`.

### The map

`scripts/mathgraph-map.jsonl` logs imported pages with text digests for later
mathgraph diffs. Never edit, remove or move its lines;
`scripts/graph/check_mathgraph_map.py` enforces its schema and growth.

## Graph-sync batches

A batch syncs the graph with all Lean merged into `main` since the last one:
placing new modules (by [`Place:`](../contributing/working.md#place-lines),
else beside the module whose declarations they took, else in
`not-yet-classified/`), linking unambiguous planned pages from `Graph:` lines,
and running the scoped sync. A Lean range needing nothing written (e.g.
docstring-only edits) makes no batch; the next starts from the same commit.
Editors finish leftover unlinked pages, unplaced modules and overfull folders
in graph PRs.

Maintainers run `scripts/graph/graph_batch.py` (`make`, `verify`, `base`; see
docstring for procedure, trailers, `--held` and `--merged`) from a clean,
up-to-date checkout of upstream `main`, never a branch. A batch's PR needs no
refresh: git merges its [data files](data.md#the-data-files) one entity at a
time, and a conflict on one is a real one, which a new batch resolves. For a
sync outside a batch, write no `Graph-sync-through:` trailer. A reviewed
`synced` line in `scripts/graph-batch-resolved.txt` records the state of `main`
synced through; the next batch starts there. For merges outside GitHub's queue,
`--merged` takes `scripts/landing/merged_list.py`'s history, including reverted
changes. If a change stays reverted, a reviewed `withhold-pr` line withholds
that PR's description so none of its lines are applied. After an upstream merge, run
`python scripts/graph/sync_wiki.py declarations` and commit only editorial and
source changes.

### Reviewing a batch

From up-to-date `main`, run
`python3 scripts/graph/graph_batch.py verify <head commit>` and read its
output, not the editable PR description. Compare each page to check against its
new docstring (mismatches get page-problem issues), each linked page against
its declaration ([Writing pages](pages.md#writing-pages)), and each release
against the split PR it names.

## Merges

`python3 -I scripts/graph/fragments.py check --base BASE` also checks each
merge commit since `BASE` on its own, so that a commit after a bad merge does
not hide it. The required `check the graph` job runs it against a merge
group's base commit, the commit a push moved `main` from, or a manual run's
first parent.

- A merge of two branches in [the data files](data.md#the-data-files) takes each
  file from one of its parents. Git's rename detection, which pairs a deleted
  file with a similar added one, could otherwise carry a change of one entity
  onto another's file. A change the merge commit makes itself belongs in a
  commit of its own.
- A merge of a branch made before the cutover (the commit that split the
  graph's combined files into the data files), and the cutover's own, holds
  exactly what `fragments.py convert` writes: the branch's change since the
  merge base, in the data files, and no combined file. So when the branch
  changed any data, a merge that git committed without `convert` is refused,
  even one that git made without a conflict. Run `convert` in a checkout of the
  merge, `git add -A`, and amend the merge with `git commit --amend`. Where both
  sides changed the same entity, no merge passes: undo the branch's change first, as
  [A pull request from before the cutover](#a-pull-request-from-before-the-cutover) says.
- An octopus merge, and a merge of a branch made before the cutover whose two
  sides have more than one merge base, cannot be checked and are refused.
- In a shallow or partial clone that lacks the history or an object the check
  reads, it stops with exit 2 and says what to fetch;
  `check --base BASE --missing` lists the objects it lacks. For a merge of a
  branch made before the cutover it lists some of `main`'s data files only
  once that branch's combined files are fetched: fetch what it lists until it
  lists nothing.

<!-- retired-paths:begin -->

### A pull request from before the cutover

The cutover is the commit that split the combined files,
`graph/links/<Subject>.jsonl`, `scripts/taxonomy.json` and
`docs/references.bib`, into [the data files](data.md#the-data-files). A branch made
before it still changes the combined files, which `main` no longer has. Bring
it up to date from its checkout:

1. `git merge --no-commit origin/main`. The merge stays open even when git
   merges cleanly, as it does when the branch deleted a whole combined file:
   git sees that deletion and the cutover's as one change.
2. `python3 -I scripts/graph/fragments.py convert --base "$(git merge-base HEAD MERGE_HEAD)"`
   writes into the data files each row, placement and bibliography entry, and
   the taxonomy's core, that the branch changed since the merge base, and
   deletes the combined files the merge left. It finds the branch's side from
   the merge itself, and replays the deletion of a whole combined file even
   when git merged it cleanly. A change of a value's JSON type, `true` to
   `1` say, is a change. Git's rename detection can pair a combined file with
   a data file that reads alike and carry the branch's edit onto it: `convert`
   puts such a file back as `main` has it. Where `main` changed an entity that
   the branch changed too, or has a placement or entry whose name differs from
   one of the branch's only in case, it writes nothing and names each such
   conflict: stop there. For an entity both sides changed, abort the merge, undo
   the branch's change of it and start again; make the change again after the merge.
3. Resolve any conflict in other files. Then `git add -A` stages what `convert`
   wrote and deleted, which resolves the merge's conflicts on the combined files.
4. `python3 -I scripts/graph/fragments.py check --base origin/main` checks the
   result; `git commit` then ends the merge.

`convert` checks everything before it writes anything. It writes nothing when
the result would not pass `check`, or when a file it would write or delete
holds something git's merge did not put there, such as a note added to a
combined file in conflict, an edit, staged or not, of a data file, or an
executable bit set or cleared on either, staged or not: keep such an edit
elsewhere, put the file back as git left it, mode and all, and run `convert`
again.

## Rolling back the data files

Should [the data files](data.md#the-data-files) have to go back to the
combined files of before the cutover, one commit does it, from a checkout of
`main`, keeping every change made since:

1. `python3 -I scripts/graph/fragments.py export --legacy --out .` writes the
   combined files into the checkout: `graph/links/<Subject>.jsonl`,
   `scripts/taxonomy.json` and `docs/references.bib`.
2. Remove the data files, `graph/links/??/`, `graph/taxonomy/`,
   `graph/taxonomy.json` and `graph/references/`, and bring back the tools and
   documentation of before the cutover, which read only the combined files.
3. Verify it with those tools' checks, such as `scripts/check.sh preflight`,
   `autoform check graph --lean-root .` and
   `python3 scripts/graph/card_moves.py check`, before you stage it
   (`git add -A`) and commit it. Each bibliography entry comes back byte for
   byte, and the rows and placements equal as JSON, in the order and form
   `export` writes them (by key, by page and by module), which may move entries
   and move and reformat lines.

<!-- retired-paths:end -->
