# Working on a pull request

Step 2 of the [typical workflow](../../CONTRIBUTING.md#a-typical-workflow): the
rules a pull request follows while you do the work.

## Lean pull requests and graph pull requests

A pull request changes the Lean or the graph
([in detail](graph-in-pull-requests.md#lean-and-graph-pull-requests),
and [why](graph-in-pull-requests.md#why-lean-and-graph-pull-requests-are-split)):

- **A Lean pull request** changes Lean files and their rows in `provenance/`,
  and in the graph only what keeps `main`'s links whole and its linked pages
  true to the Lean (below). It runs no sync.
- **A graph pull request** changes the wiki: `blueprint/`,
  `scripts/taxonomy.json`, `scripts/wiki-sync.json`, the card move ledger and
  `scripts/mathgraph-map.jsonl`. It changes Lean only as the
  [graph rules](../BLUEPRINT.md#graph-rules) allow, and runs the sync for its
  own declarations. A pull request that changes both Lean and pages otherwise
  is a graph pull request in full; split it when you can.
- **What stays coupled:** a Lean pull request updates, in the same pull
  request, what names a declaration it renames, moves or removes, and fixes by
  hand each linked page whose declaration it restates. Provenance rows stay
  with the Lean they describe.
- **A graph-sync batch**, made with `scripts/graph_batch.py` every one or two
  hours by a maintainer, or an agent a maintainer runs, and reviewed by someone
  else, writes the pages, digests and placements of the Lean merged since.

## Say how a pull request touches the graph

- **One `Graph:` line** in each description lists the article ids (`af_…`) of
  the pages the pull request proves, fixes or extends, every planned page
  included, and adds `new` when it adds documented declarations. It is
  `Graph: none` only when the pull request changes nothing the graph shows, and
  `Graph: batch` on a graph-sync batch.
- **A `Place:` line for each new module**, `Place: <module> -> <field>` or
  `Place: <module> -> <field> | <topic>`, after the `Graph:` line. Write it as
  a plain line of the description, as the `Graph:` line is, not in a code
  block, a list, a quotation or a comment. Give one to each new module of the
  libraries the explorer shows (`MathlibExt`, `CSLibExt`, `PhyslibExt`,
  `Domains` and `WantedExt`, not their test libraries) that no placement covers
  yet, unless it takes declarations only of modules placed in one place. Write
  it before the merge, and don't edit the description afterwards. Leave
  `scripts/taxonomy.json` as it is.
- **A docstring states what its declaration states,** with its source's
  credit, and makes no mathematical claim beyond the declaration.
- **A renamed, moved or removed declaration keeps its pages:** in the same pull
  request, point each link to it at its successor, keeping every article id,
  and update the `held` markers, `duplicates` entries and Mathlib-credited rows
  that name it.
- **A restated declaration keeps its page true:** fix the page by hand in the
  same pull request, with its folder-page item if its title changes. If the
  declaration would no longer state the page's main result, or a page's own
  declaration goes with no successor, unlink the page in a graph pull request.
- **A changed docstring:** check each page that `graph sync` lists, and fix
  one that no longer says what its declaration states in a graph pull request,
  or open a page-problem issue.

[Lean and graph pull requests in detail](graph-in-pull-requests.md#the-graph-line)
gives each of these rules in full, with its reasons and edge cases.

## Public references

Files, filenames, branch names, PR titles/descriptions, and complete commit
messages must not contain private task/diff/paste identifiers, private service
links, machine names, or personal workspace paths. Keep private provenance in
private records; use public citations and repository-relative paths here.
Preserve authorship and copyright notices when correcting provenance.

To check a local branch before its first push, fetch the public base and scan
its full outgoing range. Put the intended branch name in `pr-metadata.json`
under `branch`; include `title` and `body` if you will also create a PR:

```sh
git fetch origin &&
python3 scripts/check_public_references.py \
  --base "$(git rev-parse origin/main)" --head "$(git rev-parse HEAD)" \
  --metadata pr-metadata.json
```

[Public references in detail](public-references.md) says
what the check matches and scans, how to check an update to a published
branch, and its limits.

## Graph PRs

A graph PR changes the ATLAS wiki; its content follows the
[graph rules](../BLUEPRINT.md#graph-rules). A Lean pull request's coupled
edits and a graph-sync batch don't make a pull request one: neither needs an
issue, but both need a code owner's approval. A graph PR:

- **Stays under 3,000 changed files and names its issue** (`Closes #…` or
  `Part of #…`), unless its only wiki changes are the sync's.
- **Changes no Lean outside `WantedExt`** when it is an expansion.
- **Leaves what the tools own alone**
  ([What the tools own](../BLUEPRINT.md#what-the-tools-own)).
- **Has a code owner's approval after its last push, and Codex's review;**
  while Codex's review is not required, [How PRs merge](../infra/merging.md#how-prs-merge) says
  what stands in.

[Graph PRs in detail](graph-in-pull-requests.md#graph-prs-in-detail)
gives the exceptions in full, and why.

