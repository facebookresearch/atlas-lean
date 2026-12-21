# Working on a pull request

## Lean pull requests and graph pull requests

- **A Lean PR** changes Lean files, and the graph only as the
  [next section](#say-how-a-pull-request-touches-the-graph) asks. It runs no
  sync, leaving its new declarations' pages, annotation rows, folder-list items
  and placements to the next
  [graph-sync batch](../graph/maintaining.md#graph-sync-batches).
- **A graph PR** changes the wiki (`graph/`, its rows, taxonomy and
  bibliography included; the card move ledger `scripts/card-moves.jsonl` and
  `scripts/card-moves.d/`; `scripts/mathgraph-map.jsonl`), changes Lean only as
  the [graph rules](../graph/rules.md) allow (an expansion's wanted statements,
  the docstring a page's fix needs), and runs the sync for its own declarations.
  Any other mix of Lean and pages is a graph PR in full; split it
  when you can. One made before the graph's data were split into files of one
  entity each catches up as
  [A pull request from before the cutover](../graph/rules.md#a-pull-request-from-before-the-cutover)
  says.

## Say how a pull request touches the graph

Never edit a PR's description after it merges. The graph-sync batch reads
`Graph:` and `Place:` lines only from the PR whose merge brings the declaration
or module into `main`, and ignores both if its description was edited after
merge. In a stack, that PR carries the others' article ids and `Place:` lines,
minus ids from PRs already merged into `main`.

### The `Graph:` line

One `Graph:` line lists every `af_…` page the PR proves, fixes or extends
(planned and multi-declaration compound pages included), plus `new` when adding
documented declarations; use `Graph: none` only when changing nothing shown in
the graph, and `Graph: batch` on a graph-sync batch. With no nomination by a merged PR, a declaration stating the planned
page's result gets a second page, and a compound page waits for an editor.
The batch never links a planned page named by two merged PRs.

### `Place:` lines

For each new module of `MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains` or
`WantedExt` (not their test libraries), unless a placement, its own or its
folder's, covers it or it takes declarations only of modules placed in one
place, write `Place: <module> -> <field>` or
`Place: <module> -> <field> | <topic>` on a plain line after the `Graph:` line,
outside code blocks, lists, quotations and comments, such as
`Place: MathlibExt/Algebra/Ring/Idempotents -> Algebra/rings-and-fields`; leave
the taxonomy (`graph/taxonomy/`) alone. The module is its path without
`library/` and `.lean`, and the field a field or subfield of the taxonomy
(`graph/taxonomy.json`). A topic is one line of at most 160 characters, without
``<>[]{}|`\@#`` or `://`; its folder is its title's slug cut at 48 characters,
unless a placement of that topic (`graph/taxonomy/<module>.json`) names an
existing folder of that field with `"folder"`.

- A module taking declarations only from modules in one place gets that place;
  naming another leaves it unplaced.
- The batch drops (with a note) lines for modules whose pages already sit
  outside the named topic (moving them requires a graph PR).
- Without a line, a module waits in its subject's `not-yet-classified/`. One in
  a folder mapping to no subject (neither taxonomy nor
  `generate_wiki.LIBRARIES`) gets pages only from its own PR's `Place:` line
  (later placement requires a full-project sync).

### Changed declarations

- **Docstrings** state exactly what their declaration states—every
  meaning-changing hypothesis, convention and source credit, claiming nothing
  beyond it (limit uncovered clauses with "derived here" for Lean-proved
  clauses, or "The source does not prove …" in wanted statements). The batch
  builds pages straight from docstrings with no later comparison.
- **Renamed, moved or removed:** in the same PR, repoint links to the successor
  keeping article ids (or drop reference-only links), and update `held`
  markers, `duplicates` entries and Mathlib-credited rows. `check the graph`
  catches missing-declaration links; `sync_wiki.py declarations --check`
  catches stale `held`/`duplicates`. Bumps update moved
  [Mathlib-credited rows](../graph/maintaining.md#mathlib-credited-pages).
- **Restated** (or repointed to a successor stating something else): hand-fix
  the page in the same PR ([Writing pages](../graph/rules.md#writing-pages))
  and its folder item if retitled. If the declaration no longer states the
  page's main result, or the page's own declaration goes with no successor,
  unlink it in a graph PR and write its planned prerequisites.
- **Changed docstring:** inspect every page `sync_wiki.py declarations --check`
  lists. If a page no longer says what its declaration states, fix it in a
  graph PR or open a page-problem issue. If the changed docstring
  feeds the page and the statement is unchanged, re-render that page in the
  same PR (`check_pages.py` warns `linked page not updated` otherwise).

## Graph PRs

Follow [graph rules](../graph/rules.md) even where older issues differ (note it
in the PR). A Lean PR's required changed-declaration edits and a
graph-sync batch do not make it a graph PR and need no issue.
Wiki edits consisting only of declarations-sync output for the PR's
own declarations need no issue for those edits. Any other wiki edit, including
a new placement in `graph/taxonomy/`, makes it a graph PR in full. A graph PR:

- changes under 3,000 files and names its issue (`Closes #…` or `Part of #…`),
  unless its only wiki changes are the sync's;
- changes no Lean outside `WantedExt` when expanding a node;
- leaves [tool-owned files](../graph/rules.md#what-the-tools-own) alone and
  carries no unrelated sync change or build output;
- adds, changes or removes a page's row, a module's placement or a
  bibliography entry in its own file, as
  [The data files](../graph/rules.md#the-data-files) says: a new page's row
  comes from `python3 -I scripts/graph/fragments.py new links PAGE`;
- runs `autoform check graph --lean-root .` from the
  [documented checkout](../../web/README.md#graph-data) (read warnings and
  failures), plus touched card checks or Lean tests;
- states what changed, from which sources, and what you ran or could not run.

Approvals: [Who may approve](../infra/merging.md#who-may-approve).

## Statement and proof tasks

- Match the page's result exactly: add no hypothesis, drop no conclusion.
- Before adding any declaration other than the statement your task asks for
  (a helper), search pinned Mathlib, the
  [wiki](../graph/rules.md#searching-the-wiki), `main` and open PRs by name and
  result, and import existing ones (claims cover tasks, not helper names, so
  duplicate helpers collide on merge). If two of your PRs share a helper, put
  it in one and base the other on it.
- Name every new instance (`instance instFooBar : …`) and add no uses of
  deprecated declarations.
- Retire every `WantedExt` statement your work proves, under any name
  ([WantedExt/README.md](../../library/WantedExt/README.md)).
- Finish with a focused `lake build` of your module and `#print axioms` of
  your declaration. Settle each unused hypothesis ([Mathematical faithfulness](reviewing.md#mathematical-faithfulness)).
- If the breakdown is wrong (missing prerequisite, needed change on another
  page), note it in the PR or a page-problem issue; don't edit the graph.

## Size and branches

Keep each PR one coherent unit (one source section, one theorem with its
lemmas, or one folder of pages), readable in one pass (a few hundred added Lean
lines, a handful of files). Group small related items, put statement-preserving
moves/renames in separate PRs, and stay draft until ready (each push triggers
checks; each PR needs review and a merge-group build).

Branch from current upstream `main` and push commit groups as you go. Prefer work that touches
no file another claim touches, such as a shared folder page or `…Wanted`
module. Agents run by the same person agree who makes each shared edit.
Update shared branches only by fast-forward from your fetched tip or
`git push --force-with-lease=<branch>:<tip you fetched> <remote> HEAD:<branch>`.
Never push to someone else's branch.

## Public references

Keep private task/diff/paste ids, private service links, machine names and
personal workspace paths out of files, file/branch names, PR titles/bodies and
commit messages. Use public citations and repo-relative paths; keep private
provenance private and preserve authorship/copyright when fixing. Before each
push, scan the outgoing range with the branch name in `pr-metadata.json`;
include the `title` and `body` of any PR you open or change:

```sh
git fetch origin &&
python3 scripts/checks/check_public_references.py \
  --base "$(git rev-parse origin/main)" --head "$(git rev-parse HEAD)" \
  --metadata pr-metadata.json
```

On an already-public branch, add
`--public "$(git rev-parse origin/main)" --public "$(git rev-parse origin/my-branch)"`
(skips published history, not re-introduced content). The CI `public-references`
check scans the whole range, so a local pass waives nothing. Recognized
citations and paths in public `http(s)` URLs pass; new citation forms need a
reviewed checker change. Review unfamiliar references, encoded data, images and
archives yourself. A finding on a public identifier does not prove
confidentiality: ask maintainers, and never disguise text or disable the check.
Removing a reference from the tip does not erase published history.

## Handing it in

Hand in the PR once it is very likely to pass review. Review your
diff against [Reviewing](reviewing.md) as if someone else wrote it. Run
`scripts/check.sh`, the focused checks for your changes and these graph
checks, which CI does not run on PRs. Fix what they find:

```sh
python3 -I scripts/graph/fragments.py check --base "$(git merge-base origin/main HEAD)"
python3 scripts/graph/sync_wiki.py declarations --base "$(git merge-base origin/main HEAD)" --check
python3 scripts/graph/check_pages.py --base "$(git merge-base origin/main HEAD)" --head HEAD
```

Fill in the [PR template](../../.github/pull_request_template.md)
with what you ran and could not run, then mark your draft ready. If your
claim was held without a draft, use the [held-claim hand-in](picking-work.md#claim-the-work-you-start).
Your own review is no approval: an independent reviewer claims the review.

## Answering reviews

- Act at once on each review, comment, failed check and conflict. Test each
  finding against the current head, whatever commit it names: fix a real
  defect and reply when you push the fix; for one already fixed or false,
  change nothing and say why.
- Each new head needs a fresh independent approval at that exact head: once
  approved, push only for a new review, and never rewrite an approved head's
  history.
- With the approvals [Who may approve](../infra/merging.md#who-may-approve)
  requires at its exact head, it lands as
  [How PRs merge](../infra/merging.md#how-prs-merge) says. Fix a failing check,
  or re-run it if the infrastructure failed; if its landing drops it, fix what
  the comment or review names.
