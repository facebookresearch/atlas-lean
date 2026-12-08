# Lean and graph pull requests in detail

This page details
[Lean pull requests and graph pull requests](../../CONTRIBUTING.md#lean-pull-requests-and-graph-pull-requests),
[Say how a pull request touches the graph](../../CONTRIBUTING.md#say-how-a-pull-request-touches-the-graph)
and [Graph PRs](../../CONTRIBUTING.md#graph-prs) in CONTRIBUTING.md: each
rule in full, with its reasons and edge cases.

## Lean and graph pull requests

A pull request changes the Lean or the graph:

- **Lean side:** Lean files and their rows in `provenance/`. A **Lean pull
  request** changes these, and in the graph only what keeps `main`'s links
  whole and its linked pages true to the Lean (below). It runs no sync: the next
  [graph-sync batch](../BLUEPRINT.md#graph-sync-batches) gives its new
  documented declarations their pages, annotation rows and folder lists, writes
  their docstring digests, and places the new modules that a `Place:` line names
  or that take declarations only of modules `scripts/taxonomy.json` already
  places, all in one place.
- **Graph side:** everything under `blueprint/`, and `scripts/taxonomy.json`,
  `scripts/wiki-sync.json`, the card move ledger (`scripts/card-moves.jsonl`
  and `scripts/card-moves.d/`) and
  `scripts/mathgraph-map.jsonl`. A **graph pull request** changes the wiki.
  It changes Lean only as the [graph rules](../BLUEPRINT.md#graph-rules)
  allow, such as an expansion's wanted statements or the docstring a page's fix
  needs, and then runs the sync for its own declarations
  ([Graph PRs](#graph-prs-in-detail)). A pull request that changes both Lean
  and pages, other than as the next item allows, is a graph pull request in
  full; split it when you can.
- **What stays coupled:** a Lean pull request that renames, moves or removes a
  declaration updates, in the same pull request, the links, `held` markers and
  `duplicates` entries that name it; one that changes what a linked page says,
  by changing the statement of the page's declaration or by pointing the
  page's link at a successor that states something else, fixes that page by
  hand in the same pull request, with its folder-page item if the fix changes
  its title; and a bump updates the rows of the
  Mathlib-credited pages whose declarations it moves
  ([below](#docstrings-and-changed-declarations)). Removing a
  page's own declaration with no successor stays a graph change. Provenance
  rows stay with the Lean they describe.
- **Placement:** a new module says where it goes on a `Place:` line, unless a
  placement already covers it, its own or its folder's, or it takes declarations
  only of modules that `scripts/taxonomy.json` on `main` already places, by
  their own entry or their folder's, all in one place, which the batch then
  gives it. Otherwise the batch leaves it in its subject's `not-yet-classified/`
  folder for an editor to place. A module in a folder that is no subject gets
  pages from a `Place:` line in its own pull request; placed later, it needs a
  sync over the whole project to get them.

A **graph-sync batch** is the pull request `scripts/graph_batch.py` makes on
a fresh `main`, one at a time, every one or two hours: a maintainer,
or an agent a maintainer runs, makes it, and someone else reviews it. When no
batch has merged for several hours, any maintainer may make one. Pull
requests opened before this rule may land with the graph files they carry.
[Graph-sync batches](../BLUEPRINT.md#graph-sync-batches) says how a batch is
made, and how far `main`'s graph and the site trail its Lean.

## The `Graph:` line

Each pull request description has one `Graph:` line, which ties its Lean to the
[graph](../BLUEPRINT.md#graph-rules). It lists the article ids (`af_…`) of the
pages the pull request proves, fixes or extends, such as the ready tasks it
takes, and adds `new` when it adds documented declarations, which get pages
under [Maintaining articles](../BLUEPRINT.md#maintaining-articles). It is
`Graph: none` only when the pull request changes nothing the graph shows, and
`Graph: batch` on a graph-sync batch. Name every planned page it proves, fixes
or extends, compound ones included, which only several of its declarations state
together: the batch links a planned page only when a merged pull request's
`Graph:` line names it, and otherwise gives a declaration that states it a page
of its own where its module's pages go, so that one result has two pages; a
compound page it leaves to an editor, holding back those declarations' pages
([Graph-sync batches](../BLUEPRINT.md#graph-sync-batches)). The batch reads
only the description of the pull request whose merge into `main` brings a
declaration or module in, so that description carries its article ids and
`Place:` lines. In a stack, the pull request whose merge into `main` brings in
the work of others carries their lines; drop the article ids of any that merged
into `main` before it, as the batch links no planned page that two merged pull
requests name.

## `Place:` lines in detail

- **Each new module says where it goes.** Add a line for it after the `Graph:`
  line, `Place: <module> -> <field>`, or `Place: <module> -> <field> | <topic>`
  to name its topic, with the module as a path without `.lean` and a field or
  subfield of `scripts/taxonomy.json`:

  ```text
  Place: MathlibExt/Algebra/Ring/Idempotents -> Algebra/rings-and-fields
  ```

  Write it as a plain line of the description, as the `Graph:` line is: the
  batch reads only the lines that GitHub shows as plain text, none in a code
  block, a list, a quotation or a comment. Give a line to each new module of
  the libraries the explorer shows (`MathlibExt`, `CSLibExt`, `PhyslibExt`,
  `Domains` and `WantedExt`, not their test libraries) that no placement
  covers yet, neither its own nor its folder's, unless it takes declarations
  only of modules that `scripts/taxonomy.json` on `main` already places, by
  their own entry or their folder's, all in one place: the batch gives it that
  place, and a line naming another place would leave it unplaced, as its moved
  pages already sit there. The batch reads the line once the pull request has
  merged ([Graph-sync batches](../BLUEPRINT.md#graph-sync-batches)), so
  write it before then and don't edit the description afterwards: the batch
  leaves out every `Place:` line of a description edited after the merge. It
  also leaves out, with a note, one for a module whose pages are already
  outside the topic it names: moving them is a graph pull request's. Leave
  `scripts/taxonomy.json` as it is.
  The paragraphs below give a topic's form and folder, and where the batch
  puts a module that has no line.

A topic is one line of at most 160 characters with none of ``<>[]{}|`\@#``
and no address (`://`). Its folder is its title's slug cut at 48 characters,
unless a placement of that topic in `scripts/taxonomy.json` names a folder
that exists right in the field with `"folder"`, as an editor's graph pull
request may for a longer title.

Without a line, the batch places a module only as the Placement item of
[Lean pull requests and graph pull requests](#lean-and-graph-pull-requests)
says, often in its subject's `not-yet-classified/` folder, and a module in a
folder that is no subject, one that neither the taxonomy nor
`generate_wiki.LIBRARIES` maps to one, that the batch places no other way
gets no pages at all.

## Docstrings and changed declarations

- **A docstring states what its declaration states.** Give the docstring of each
  documented declaration the pull request adds or changes exactly what the
  declaration states, every hypothesis and convention that changes the meaning
  ([Writing pages](../BLUEPRINT.md#writing-pages)), and its source's credit,
  limited where the source does not cover a clause: "derived here" for a clause
  the Lean proves, or, in a wanted statement, whose Lean proves nothing yet,
  "The source does not prove …". It makes no mathematical claim beyond the
  declaration: the batch makes the declaration's page from its docstring, which
  becomes the page's statement, and no later review compares that page with the
  Lean. What the source claims beyond the declaration may go under the page's
  `## Remarks` later, as Writing pages says.
- **A renamed, moved or removed declaration keeps its pages.** In the same pull
  request, point each link to it at its successor, keeping every article id. A
  link that is only a reference may instead be removed: the page keeps its own
  declaration. Update or remove a `held` marker or a `duplicates` entry that
  names it in the same way, and a Lean or Mathlib bump updates the row of a
  Mathlib-credited page whose declaration it moves
  ([Mathlib-credited pages](../BLUEPRINT.md#mathlib-credited-pages)). These
  edits keep a Lean pull request a Lean pull request. `check the graph` fails
  on a link to a declaration the Lean lacks; a `held` marker or `duplicates`
  entry left naming one is reported only by the advisory `graph sync`, and stops
  every batch until it is fixed, so fix it here.
- **A restated declaration keeps its page true.** When the pull request changes
  what a declaration that a page links states, or points a page's link at a
  successor that states something else, fix the page by hand in the same pull
  request, as [Writing pages](../BLUEPRINT.md#writing-pages) says for a linked
  page: its statement then states exactly what the declaration states, and what
  its sources claim beyond that moves to its `## Remarks`. If the fix changes
  the page's title, change the page's item on its folder page to match. These
  edits keep a Lean pull request a Lean pull request; like every change under
  `blueprint/`, they need a code owner's approval. Leave the declaration's
  docstring digest to the batch. If the declaration would no longer state the
  page's main result, change it in a graph pull request that unlinks the page
  and writes its prerequisites, as for a declaration removed with no successor
  (below).
- **A page's own declaration removed with no successor** leaves a planned page
  ([Writing pages](../BLUEPRINT.md#writing-pages)), which needs its own
  prerequisites: remove the declaration in a graph pull request that unlinks
  the page and writes them.
- **A changed docstring** of a declaration that has a page: `graph sync` lists
  the page, to check. For a page whose declaration's statement is unchanged, if
  the new docstring shows that the page does not say what the declaration
  states, fix the page in a graph pull request, or open a
  [page-problem issue](https://github.com/facebookresearch/atlas-lean/issues/new?template=page-problem.yml).
  The batch records the new digest.

## Graph PRs in detail

A graph PR changes the ATLAS wiki; its content follows the
[graph rules](../BLUEPRINT.md#graph-rules). Two kinds of wiki change don't
make a pull request one: a Lean pull request's edits for the declarations it
renames, moves, removes or restates (links, `held` markers, `duplicates`
entries and Mathlib-credited rows, and its fixes of the linked pages of the
declarations it restates, with the folder-page item of a page whose title a fix
changes; see [Say how a pull request touches the
graph](../../CONTRIBUTING.md#say-how-a-pull-request-touches-the-graph)),
whose links `check the graph` checks and whose markers and entries
`graph sync` reports, and a graph-sync batch, which
`scripts/graph_batch.py verify` shows to be exactly what the tools write for
what `main` merged ([Graph-sync batches](../BLUEPRINT.md#graph-sync-batches)).
Neither needs an issue, but both need a code owner's approval, as every change
to a code-owned path does; Codex still reviews them, and a batch's reviewer
runs `verify` on its exact head from an up-to-date checkout of `main`, never
from the batch's own branch.
Unlinking a page's own declaration with no successor is not one of them, nor is
unlinking a page whose main result a restated declaration no longer states.
When a graph PR's only wiki changes are what `scripts/sync_wiki.py
declarations` writes for its own declarations, as the `graph sync` check
reports, it needs no issue for them, but they need a code owner's approval, as
every change to a code-owned path does; Codex still reviews them. Any other
code-owned file the pull request changes, the sync's own code included, still
needs a code owner's approval. Any other wiki change, a new place in
`scripts/taxonomy.json` included, makes it a graph PR in full.

- **Keep it under 3,000 changed files and name its issue** (`Closes #…` or
  `Part of #…`); a pull request whose only wiki changes are the sync's, as
  above, need not name one. GitHub shows at most 3,000 files in one diff.
- **An expansion changes no Lean outside `WantedExt`,** so its reviewer need
  not also review proofs.
- **Leave what the tools own alone** ([What the tools
  own](../BLUEPRINT.md#what-the-tools-own)).
- **A code owner approves it** (`.github/CODEOWNERS`) after its last push (a
  new push dismisses earlier approvals), **and Codex reviews it:**
  a maintainer comments `@codex` in the PR conversation to request it
  (automatic reviews are disabled while the review budget is out); on a fork
  PR outside `codex.yml`'s trusted list the review stays advisory. While
  Codex's review is not required,
  [How PRs merge](../../CONTRIBUTING.md#how-prs-merge) says what stands in.
  Agents produce graph changes faster than people can check them, and a poor
  expansion spreads into every task below it.

## Why Lean and graph pull requests are split

Why: of the 379 pull requests merged into `main` from 24 November 18:22 to
25 November 17:04 UTC,

- **Conflicts:** 217 (57%) changed both Lean and graph files, and graph files
  are shared: `scripts/taxonomy.json` was in 55% of all the merges,
  `blueprint/links/` in 18%, folder pages in 16% and `scripts/wiki-sync.json`
  in 13%. One rewrite of `scripts/wiki-sync.json`
  ([#8044](https://github.com/facebookresearch/atlas-lean/pull/8044), 110,062
  of its 110,064 lines) or one large pull request
  ([#7617](https://github.com/facebookresearch/atlas-lean/pull/7617), 2,830
  files) made most open pull requests that carried digests conflict, and
  [#7690](https://github.com/facebookresearch/atlas-lean/pull/7690) appended
  317 lines to one folder page. Lean pull requests now share only the
  provenance files, which were in 59% of the merges.
- **Review:** in 167 of those 217 (77%), the graph change was only
  `scripts/taxonomy.json`, placing new modules. A `Place:` line now carries
  that choice, the batch gives a module that takes a placed module's
  declarations its place, and `scripts/graph_batch.py verify` shows that the
  rest of a batch is exactly the sync's output.
- **CI:** little changes, as Blueprint Pages already built the site for only 47
  of those 217; but a Lean pull request that fixes no page needs no graph check
  beyond `check the graph`, and a batch changes no Lean, so its build has
  nothing to rebuild.
- **Throughput:** Lean pull requests merge without waiting on graph work, as
  most of the 125 Lean-only ones already did: 71 added a module that nothing
  placed, with no page.

Linked pages stay with the Lean: the batch never changes what an existing
statement page states, so a linked page whose declaration a Lean pull request
restates would keep the old statement until someone fixed it by hand. That pull
request's author and reviewers know best what changed, and a statement page is
not one of the shared files above, so the fix goes in the same pull request,
with the page's item on its folder page when the fix changes its title.
