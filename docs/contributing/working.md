# Working on a pull request

## Lean pull requests and graph pull requests

- **A Lean pull request** changes Lean files, and the graph only as the
  [next section](#say-how-a-pull-request-touches-the-graph) asks. It runs no
  sync: a later
  [graph-sync batch](../graph/maintaining.md#graph-sync-batches) writes its
  new declarations' pages, annotation rows, folder-list items, digests and
  placements.
- **A graph pull request** changes the wiki: `graph/`,
  `scripts/taxonomy.json`, `scripts/wiki-sync.json`, the card move ledger
  (`scripts/card-moves.jsonl`, `scripts/card-moves.d/`) and
  `scripts/mathgraph-map.jsonl`. It changes Lean only as the
  [graph rules](../graph/rules.md) allow, such as an expansion's wanted
  statements or the docstring a page's fix needs, and runs the sync for its
  own declarations. A pull request that changes Lean and pages in any other
  way is a graph pull request in full; split it when you can.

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
- **A changed docstring:** check each page that the declarations sync's
  `--check` lists ([The declarations sync](../graph/maintaining.md#the-declarations-sync)).
  Fix one that no longer says what its declaration states in a graph pull
  request, or open a page-problem issue.

Details: [The `Graph:` line](graph-in-pull-requests.md#the-graph-line),
[`Place:` lines](graph-in-pull-requests.md#place-lines),
[Changed declarations](graph-in-pull-requests.md#changed-declarations).

## Size

Each pull request carries one coherent unit of work: one section of a source,
one theorem with the lemmas it needs, or one folder of pages. Every pushed head
triggers checks and every pull request needs a review and a merge-group build,
so group small related items; keep a pull request readable in one pass (a few
hundred added Lean lines and a handful of files); put moves and renames that
change no statement in their own pull requests; and keep a draft until it is
ready, pushing groups of commits as you go.

## Public references

Files, file names, branch names, pull request titles and descriptions, and
whole commit messages must not contain private task, diff or paste ids,
private service links, machine names or personal workspace paths. Use public
citations and repository-relative paths; keep private provenance in private
records, and keep authorship and copyright notices when you correct it.

Before each push, check the outgoing range, with the branch name (and the
`title` and `body` of any pull request you open or change) in
`pr-metadata.json`:

```sh
git fetch origin &&
python3 scripts/checks/check_public_references.py \
  --base "$(git rev-parse origin/main)" --head "$(git rev-parse HEAD)" \
  --metadata pr-metadata.json
```

For a branch that is already public, also pass
`--public "$(git rev-parse origin/main)" --public "$(git rev-parse origin/my-branch)"`:
it skips only history the public already has, not content a push brings back.
The `public-references` check on the pull request scans the whole range from
the base, so a local pass waives no CI finding. Citations the checker
recognizes (`scripts/checks/check_public_references.py` lists them) and paths
inside public `http(s)` URLs pass; a new citation form needs a reviewed change
to the checker. The check is a backstop: unfamiliar private references,
encoded data, images and archive contents need your own review. A finding on a
public identifier is no proof that it is confidential: ask the maintainers,
and never disguise the text or disable the check. Removing a reference from
the tip does not erase published history, so check before you push.

## Graph PRs

A graph PR's content follows the [graph rules](../graph/rules.md). A Lean
pull request's edits for the declarations it changes, and a graph-sync batch,
don't make a pull request one, and need no issue. A graph PR:

- **stays under 3,000 changed files and names its issue** (`Closes #…` or
  `Part of #…`), unless its only wiki changes are the sync's;
- **changes no Lean outside `WantedExt`** when it is an expansion;
- **leaves [what the tools own](../graph/rules.md#what-the-tools-own) alone.**

[Who may approve](../infra/merging.md#who-may-approve) says which approvals
it needs. Exceptions:
[Graph PRs in detail](graph-in-pull-requests.md#graph-prs-in-detail).
