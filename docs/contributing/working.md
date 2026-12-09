# Working on a pull request

## Lean pull requests and graph pull requests

- **A Lean pull request** changes Lean files and their rows in `provenance/`,
  and the graph only as the
  [next section](#say-how-a-pull-request-touches-the-graph) asks. It runs no
  sync: the next graph-sync batch writes its new declarations' pages,
  annotation rows, folder-list items, digests and placements.
- **A graph pull request** changes the wiki: `blueprint/`,
  `scripts/taxonomy.json`, `scripts/wiki-sync.json`, the card move ledger
  (`scripts/card-moves.jsonl`, `scripts/card-moves.d/`) and
  `scripts/mathgraph-map.jsonl`. It changes Lean only as the
  [graph rules](../graph/rules.md) allow, such as an expansion's wanted
  statements or the docstring a page's fix needs, and runs the sync for its
  own declarations. A pull request that changes Lean and pages in any other
  way is a graph pull request in full; split it when you can.
- **A graph-sync batch** is made with `scripts/graph_batch.py`, one at a time,
  every one or two hours, by a maintainer or an agent a maintainer runs, and
  reviewed by someone else; when none has merged for several hours, any
  maintainer may make one
  ([Graph-sync batches](../graph/maintaining.md#graph-sync-batches)).

Provenance rows stay with the Lean they describe.

## Say how a pull request touches the graph

- **One `Graph:` line** in each description lists the article ids (`af_…`) of
  the pages the pull request proves, fixes or extends, every planned page
  included, plus `new` when it adds documented declarations. It is
  `Graph: none` only when the pull request changes nothing the graph shows,
  and `Graph: batch` on a graph-sync batch.
- **A `Place:` line**, `Place: <module> -> <field>` or
  `Place: <module> -> <field> | <topic>`, as a plain line after the `Graph:`
  line (not in a code block, list, quotation or comment), for each new module
  of `MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains` or `WantedExt` (not
  their test libraries), unless a placement, its own or its folder's, covers
  it, or it takes declarations only of modules placed in one place. Write it
  before the merge and don't edit the description afterwards. Leave
  `scripts/taxonomy.json` as it is.
- **A docstring states exactly what its declaration states,** with every
  hypothesis and convention that changes the meaning, and its source's credit,
  and makes no mathematical claim beyond the declaration.
- **A renamed, moved or removed declaration keeps its pages:** in the same
  pull request, point each link to it at its successor, keeping every article
  id, and update the `held` markers, `duplicates` entries and Mathlib-credited
  rows that name it.
- **A restated declaration keeps its page true:** fix the page by hand in the
  same pull request, and its folder-page item if its title changes. If the
  declaration would no longer state the page's main result, or a page's own
  declaration goes with no successor, unlink the page in a graph pull request.
- **A changed docstring:** check each page that `graph sync` lists. Fix one
  that no longer says what its declaration states in a graph pull request, or
  open a page-problem issue.

Details: [The `Graph:` line](graph-in-pull-requests.md#the-graph-line),
[`Place:` lines](graph-in-pull-requests.md#place-lines),
[Changed declarations](graph-in-pull-requests.md#changed-declarations).

## Public references

Files, file names, branch names, pull request titles and descriptions, and
whole commit messages must not contain private task, diff or paste ids,
private service links, machine names or personal workspace paths. Use public
citations and repository-relative paths; keep private provenance in private
records, and keep authorship and copyright notices when you correct it.

Before the first push, check the whole outgoing range, with the branch name
(and the `title` and `body` of any pull request you will open) in
`pr-metadata.json`:

```sh
git fetch origin &&
python3 scripts/check_public_references.py \
  --base "$(git rev-parse origin/main)" --head "$(git rev-parse HEAD)" \
  --metadata pr-metadata.json
```

[Public references in detail](public-references.md) covers updates to a
published branch and the check's limits.

## Graph PRs

A graph PR's content follows the [graph rules](../graph/rules.md). A Lean
pull request's edits for the declarations it changes, and a graph-sync batch,
don't make a pull request one: neither needs an issue, but both need a code
owner's approval. A graph PR:

- **stays under 3,000 changed files and names its issue** (`Closes #…` or
  `Part of #…`), unless its only wiki changes are the sync's;
- **changes no Lean outside `WantedExt`** when it is an expansion;
- **leaves [what the tools own](../graph/rules.md#what-the-tools-own) alone;**
- **has a code owner's approval after its last push**
  ([How PRs merge](../infra/merging.md#how-prs-merge) gives the rest).

Exceptions:
[Graph PRs in detail](graph-in-pull-requests.md#graph-prs-in-detail).
