# Contributing to ATLAS

We want to make contributing to this project as easy and transparent as
possible.
[How work moves through ATLAS](docs/atlas-workflows.md) draws the life of a
pull request, from pick to merge, in one diagram.

## Ways to help

People and agents work on ATLAS side by side, and writing Lean is only one way
to help:

- **Formalize a result.** Take a statement to write in Lean or to prove
  ([Picking a task](#picking-a-task)) and open a pull request.
- **Check a page.** Compare it with its source and, when it links a Lean
  declaration, with that declaration too: Lean checks proofs, not whether a
  statement means what was intended, so this takes readers. A page with no
  Lean link is checked against its source alone; its declaration may not exist
  yet, or may be held back until a known problem is fixed
  ([Writing pages](docs/BLUEPRINT.md#writing-pages)). Search the open issues,
  then
  [report a page problem](https://github.com/facebookresearch/atlas-lean/issues/new?template=page-problem.yml);
  [Mathematical faithfulness](docs/contributing/reviewing.md#mathematical-faithfulness)
  lists what to compare. The pull request that fixes it says `Closes #…`.
- **Review an area against a source.** Each open
  [`source-review`](https://github.com/facebookresearch/atlas-lean/labels/source-review)
  issue names a source and the folders to start from: add the source's central
  definitions and results that the graph lacks, check the existing pages
  against it, and propose the changes as pull requests. Where the issue and the
  [graph rules](docs/BLUEPRINT.md#graph-rules) differ, follow the rules and say
  so in the pull request.
- **Propose a target.** To ask for results the site lacks,
  [propose a target](https://github.com/facebookresearch/atlas-lean/issues/new?template=target.yml):
  give a source for each result and say what has to be on the site for the
  issue to close. For whole areas, see the roadmaps labelled
  [`community-roadmap`](https://github.com/facebookresearch/atlas-lean/labels/community-roadmap)
  (contributed by collaborators) and
  [`tauceti-roadmap`](https://github.com/facebookresearch/atlas-lean/labels/tauceti-roadmap)
  (to bring in from Tau Ceti).
- **Improve the tools and the agent skills.** Pull requests to `scripts/`, the
  workflows, [`AGENTS.md`](AGENTS.md) and the skills in `.agents/skills/`
  follow the steps below. A code owner (`.github/CODEOWNERS`) approves a
  change to `.github/`, the scripts the required checks run, `CONTRIBUTING.md`,
  `docs/contributing/` (the review guide included), `docs/atlas-workflows.md`,
  `AGENTS.md`, `CLAUDE.md`, `.agents/`, `.claude/` or `.autoform/`: these files
  steer CI, the automated reviews and the agents that work here.
  Agent-facing skills for work specific to ATLAS go in `.agents/skills/`.
  Human-facing skills, which people install with AutoformBot and call by name,
  such as `/autoform:setup`, go in
  [AutoformBot](https://github.com/facebookresearch/autoform-bot), with the
  skills they call.
- **Build on the data.** The site publishes
  [`tasks.json`](https://facebookresearch.github.io/atlas-lean/tasks.json) and
  [`dependencies/index.json`](https://facebookresearch.github.io/atlas-lean/dependencies/index.json):
  the ready tasks, and every node of the dependency explorer with its status
  and its relations. Both are public; their formats can still change. The
  explorer's scope and chapter files, which the index's `data_url` values
  name, are gzipped (`.json.gz`), and so is Autoform's manifest of the render,
  published as `publication.json.gz`.

## Picking a task

The [site](https://facebookresearch.github.io/atlas-lean/) lists the
formalization tasks that are ready now: statements to write in Lean and
statements to prove, as `autoform work` finds them
([What the tools own](docs/BLUEPRINT.md#what-the-tools-own)). It publishes
them as
[`tasks.json`](https://facebookresearch.github.io/atlas-lean/tasks.json), which
each `main` build writes with `autoform work list --json`, together with the
commit it was computed from. You don't need to build the repository to pick
one, and people and agents follow the same steps:

1. With no specific task or kind of work assigned, run
   `python3 scripts/next_task.py`, with a GitHub token in `GH_TOKEN`;
   `--json` prints the suggestions for agents in **`next`**. No flag is needed
   for graph work. All `-n` suggestions are alternatives for **one new task
   of the allocated category**—claim one, not the whole menu.
2. Skip a task that an open pull request names, by its article id (`af_…`) or
   its Lean declaration, in its title, body or branch. `next_task.py` skips
   those, including those an older pull request names, in its title, branch or
   code, by the end of a declaration's name that no other task shares, and the
   tasks of pull requests merged into `main` since `tasks.json` was computed.
   It also skips graph nodes named by their node id or page path, and those
   whose exact `claim_target` a description gives on a `Nodes:` line.
3. Open a draft pull request early with the returned **`claim_target`**:
   an article id for formalization, a node id for graph work. Mark it ready
   for review when it is done, or close it if you stop. Read a graph node's
   page and annotation before claiming it; if your launch instructions also
   ask for an `af_` id, include its annotation's id as well as the node id.

Graph-building tasks come from the [nodes still to expand](docs/BLUEPRINT.md#nodes-still-to-expand),
which each `main` build publishes as
[`graph-tasks.json`](https://facebookresearch.github.io/atlas-lean/graph-tasks.json)
with `tasks.json`'s commit and date. Their rows in `next` have **`phase: graph`**
and a node-id `claim_target`; they are not ready-to-formalize Autoform rows.
Use the [graph skill](.agents/skills/atlas-graph-pr/SKILL.md), rather than
filtering them out as non-Lean tasks. Read the page's `## Expansion` section
first: an imported page may only need a missing link
([Pages imported from mathgraph](docs/BLUEPRINT.md#pages-imported-from-mathgraph)),
and other nodes follow [Expanding a node](docs/BLUEPRINT.md#expanding-a-node).

The picker targets 1/4 graph work across claiming PRs. [Picking tasks in
detail](docs/contributing/picking-tasks.md) gives its allocation rule, its
options (`--domain`, `--type`) and the weights that say
[which areas come first](docs/contributing/picking-tasks.md#which-areas-come-first).

Proving a task needs a built checkout. `lake exe cache get` fetches only
Mathlib's build, and ATLAS's own modules take hours to build from source, so
start from CI's build of `main` instead. It needs a `gh` login, `zstd` and
about 15 GB free:

```sh
lake exe cache get    # Mathlib
scripts/get_build.sh  # ATLAS, from CI's build of the nearest commit of main
lake build            # what changed since
```

## Pull Requests
We actively welcome your pull requests.

1. Fork the repo and create your branch from `main`.
2. If you've added code that should be tested, add tests.
3. If you've changed APIs, update the documentation.
4. Ensure the test suite passes.
5. Make sure your code lints.
6. If you haven't already, complete the Contributor License Agreement ("CLA").

### Claim the work you start

Many people and agents open pull requests here at once. Claim a substantial
piece of work before you start it, so that others can steer around it:

- **Open a draft pull request** when you start, as
  [Picking a task](#picking-a-task) says. Its title names the topic, and its
  description names each ready formalization task on a `Tasks: af_…` line,
  and each graph task by its node-id `claim_target` on a `Nodes: …` line.
  Include the graph node's annotation id as well when your launch instructions
  require an article-id claim. When the work takes on an issue, such as a source-review
  issue, a page problem or a target, also comment on the issue that you are
  working on it, with a link to the draft. The draft claims its tasks until it
  is closed: mark it ready for review when it is done, or close it if you stop
  and then say so on any issue you commented on. If a draft that names a task
  you want has had no push for a week, ask on it whether its author goes on.
- **Or open an issue** whose title starts with `[Claim]` and that names the
  area, the modules or the task ids you are taking, for work that spans several
  pull requests. It is a claim while it is open and has been updated in the
  last 30 days: comment on it to renew it, and close it to release it. Link it
  from each pull request that continues it.

Look for an open pull request and an active `[Claim]` issue that cover the work
before you start, and read the comments on the work's issue if it has one;
`next_task.py` skips the tasks that open pull requests name, but does not read
issues. A pull request that only cites a tracking issue, as the proofs of ready
statements cite
[#6002](https://github.com/facebookresearch/atlas-lean/issues/6002), does not
take it on and leaves no comment there: the issue's page lists the pull
requests that cite it. When two claims cover the same task, the one that has
been active longer without a break keeps it; a pull request that continues an
active `[Claim]` issue counts from the issue. A claim only saves duplicated
work: it reserves nothing else, and anyone may still review, fix or improve
merged code.

To update a branch that someone else may also push to, such as another
contributor's pull request, push a fast-forward of the tip you fetched. If you
must rewrite it, use
`git push --force-with-lease=<branch>:<tip you fetched> <remote> HEAD:<branch>`,
which refuses the rewrite if the branch no longer points at the tip you
fetched.

### Lean pull requests and graph pull requests

A pull request changes the Lean or the graph:

- **Lean side:** Lean files and their rows in `provenance/`. A **Lean pull
  request** changes these, and in the graph only what keeps `main`'s links
  whole and its linked pages true to the Lean (below). It runs no sync: the next
  [graph-sync batch](docs/BLUEPRINT.md#graph-sync-batches) gives its new
  documented declarations their pages, annotation rows and folder lists, writes
  their docstring digests, and places the new modules that a `Place:` line names
  or that take declarations only of modules `scripts/taxonomy.json` already
  places, all in one place.
- **Graph side:** everything under `blueprint/`, and `scripts/taxonomy.json`,
  `scripts/wiki-sync.json`, the card move ledger (`scripts/card-moves.jsonl`
  and `scripts/card-moves.d/`) and
  `scripts/mathgraph-map.jsonl`. A **graph pull request** changes the wiki.
  It changes Lean only as the [graph rules](docs/BLUEPRINT.md#graph-rules)
  allow, such as an expansion's wanted statements or the docstring a page's fix
  needs, and then runs the sync for its own declarations
  ([Graph PRs](#graph-prs)). A pull request that changes both Lean and pages,
  other than as the next item allows, is a graph pull request in full; split it
  when you can.
- **What stays coupled:** a Lean pull request that renames, moves or removes a
  declaration updates, in the same pull request, the links, `held` markers and
  `duplicates` entries that name it; one that changes what a linked page says,
  by changing the statement of the page's declaration or by pointing the
  page's link at a successor that states something else, fixes that page by
  hand in the same pull request, with its folder-page item if the fix changes
  its title; and a bump updates the rows of the
  Mathlib-credited pages whose declarations it moves
  ([the next section](#say-how-a-pull-request-touches-the-graph)). Removing a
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
batch has merged for several hours, any maintainer may make one. So `main`'s
graph trails its Lean by about one batch, plus the batch's review and queue
time. The site builds from `main` every six hours, so a merge can wait about
six hours for the next scheduled run, plus build and publication time. Pull
requests opened before this rule may land with the graph files they carry.

[Why Lean and graph pull requests are split](docs/contributing/graph-in-pull-requests.md#why-lean-and-graph-pull-requests-are-split)
gives the numbers behind this rule, and why linked pages stay with the Lean.

### Say how a pull request touches the graph

Each pull request description has one `Graph:` line, which ties its Lean to the
[graph](docs/BLUEPRINT.md#graph-rules). It lists the article ids (`af_…`) of the
pages the pull request proves, fixes or extends, such as the ready tasks it
takes, and adds `new` when it adds documented declarations, which get pages
under [Maintaining articles](docs/BLUEPRINT.md#maintaining-articles). It is
`Graph: none` only when the pull request changes nothing the graph shows, and
`Graph: batch` on a graph-sync batch. Name every planned page it proves, fixes
or extends, compound ones included, which only several of its declarations state
together: the batch links a planned page only when a merged pull request's
`Graph:` line names it, and otherwise gives a declaration that states it a page
of its own where its module's pages go, so that one result has two pages; a
compound page it leaves to an editor, holding back those declarations' pages
([Graph-sync batches](docs/BLUEPRINT.md#graph-sync-batches)). The batch reads
only the description of the pull request whose merge into `main` brings a
declaration or module in, so that description carries its article ids and
`Place:` lines. In a stack, the pull request whose merge into `main` brings in
the work of others carries their lines; drop the article ids of any that merged
into `main` before it, as the batch links no planned page that two merged pull
requests name.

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
  merged ([Graph-sync batches](docs/BLUEPRINT.md#graph-sync-batches)), so
  write it before then and don't edit the description afterwards: the batch
  leaves out every `Place:` line of a description edited after the merge. It
  also leaves out, with a note, one for a module whose pages are already
  outside the topic it names: moving them is a graph pull request's. Leave
  `scripts/taxonomy.json` as it is.
  [`Place:` lines in detail](docs/contributing/graph-in-pull-requests.md#place-lines-in-detail)
  gives a topic's form and folder, and where the batch puts a module that has
  no line.
- **A docstring states what its declaration states.** Give the docstring of each
  documented declaration the pull request adds or changes exactly what the
  declaration states, every hypothesis and convention that changes the meaning
  ([Writing pages](docs/BLUEPRINT.md#writing-pages)), and its source's credit,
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
  ([Mathlib-credited pages](docs/BLUEPRINT.md#mathlib-credited-pages)). These
  edits keep a Lean pull request a Lean pull request. `check the graph` fails
  on a link to a declaration the Lean lacks; a `held` marker or `duplicates`
  entry left naming one is reported only by the advisory `graph sync`, and stops
  every batch until it is fixed, so fix it here.
- **A restated declaration keeps its page true.** When the pull request changes
  what a declaration that a page links states, or points a page's link at a
  successor that states something else, fix the page by hand in the same pull
  request, as [Writing pages](docs/BLUEPRINT.md#writing-pages) says for a linked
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
  ([Writing pages](docs/BLUEPRINT.md#writing-pages)), which needs its own
  prerequisites: remove the declaration in a graph pull request that unlinks
  the page and writes them.
- **A changed docstring** of a declaration that has a page: `graph sync` lists
  the page, to check. For a page whose declaration's statement is unchanged, if
  the new docstring shows that the page does not say what the declaration
  states, fix the page in a graph pull request, or open a
  [page-problem issue](https://github.com/facebookresearch/atlas-lean/issues/new?template=page-problem.yml).
  The batch records the new digest.

### Public references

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

[Public references in detail](docs/contributing/public-references.md) says
what the check matches and scans, how to check an update to a published
branch, and its limits.

### Graph PRs

A graph PR changes the ATLAS wiki; its content follows the
[graph rules](docs/BLUEPRINT.md#graph-rules). Two kinds of wiki change don't
make a pull request one: a Lean pull request's edits for the declarations it
renames, moves, removes or restates (links, `held` markers, `duplicates`
entries and Mathlib-credited rows, and its fixes of the linked pages of the
declarations it restates, with the folder-page item of a page whose title a fix
changes; see [Say how a pull request touches the
graph](#say-how-a-pull-request-touches-the-graph)),
whose links `check the graph` checks and whose markers and entries
`graph sync` reports, and a graph-sync batch, which
`scripts/graph_batch.py verify` shows to be exactly what the tools write for
what `main` merged ([Graph-sync batches](docs/BLUEPRINT.md#graph-sync-batches)).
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
  own](docs/BLUEPRINT.md#what-the-tools-own)).
- **A code owner approves it** (`.github/CODEOWNERS`) after its last push (a
  new push dismisses earlier approvals), **and Codex reviews it:**
  a maintainer comments `@codex` in the PR conversation to request it
  (automatic reviews are disabled while the review budget is out); on a fork
  PR outside `codex.yml`'s trusted list the review stays advisory. While
  Codex's review is not required, [How PRs merge](#how-prs-merge) says what
  stands in. Agents produce graph changes faster than people can check them,
  and a poor expansion spreads into every task below it.

## How PRs merge

`main` takes changes only through GitHub's merge queue; do not push to it
directly. When a PR is ready to merge and its required checks have passed, add
it to the queue. The queue tests it on top of the current `main` and the PRs
queued ahead of it, and adds it to `main` as a merge commit only if the required
checks pass on that combined tree (**Only merge non-failing pull requests**), so
each commit the queue adds to `main`'s first-parent history has passed them on
its own tree.

[Merging in detail](docs/contributing/merging.md) gives the ways to queue a
PR, stacks and the API, the queue's limits, the retry workflow and queueing a
bump.

Before you queue a PR, run `python3 -I scripts/queue/preflight.py <number>` from
an up-to-date checkout of `main`, never from the PR's branch. It prints READY or
NOT READY and what to do next. It checks Codex's approval of the exact head and
the required checks. It checks that CI tested the head on a `main` that has the
current pins, less than 6 hours ago. It checks conflicts with `main` and the
queued PRs, and declarations that a queued PR also adds. With `--enqueue` it
queues a READY PR with `enqueuePullRequest`, pinned to the head it checked. The
[atlas-merge-queue](.agents/skills/atlas-merge-queue/SKILL.md) skill gives the
rules that no check enforces. Never push to a queued PR. Take a PR out of the
middle of the queue only when it is known to be bad. After a bump, check PRs
again before you queue them.

Codex's review job has reached no verdict on any pull request since 25 November
2026, first because of a spending limit and then because of the size of its
checkout. Until a maintainer removes this paragraph and the pointers to it,
which ends that period, no pull request needs Codex's review. Each still needs
an approval at its exact head, posted from an account attributable to a named
person (their own account, or an app or agent account whose approval names the
maintainer who runs it; not a workflow's or other shared login), by a
maintainer, someone with write access, an agent one of them runs, or a reviewer
the maintainers have vetted for it, who authored and committed none of its
commits and is on no side that did (a person and the agents acting for them
count as one side), besides every other approval this file requires. A NOT READY
from preflight whose only failure is Codex's missing verdict does not hold such
a pull request back, but `--enqueue` refuses it: a maintainer, or an agent a
maintainer runs, queues it by hand, pinned to the approved head (its merge box,
or `enqueuePullRequest` with `expectedHeadOid`), after checking that every other
item of preflight passes and that no change request stands, and says in the pull
request what was checked, which approval stands in for Codex's review, and why
its reviewer is eligible, naming the maintainers' vetting when that is the
reason. A Codex change request still blocks, even where preflight reports only a
missing verdict. One from an earlier head clears when the approval at the exact
head says how each of its findings was addressed; it may then be dismissed with
a note that lists them, and once dismissed it no longer blocks. A Codex change
request at the exact head is never dismissed, and one dismissed there still
blocks until the approval this paragraph requires, at a later head, says how
each of its findings was addressed. A change to this paragraph or its pointers
also needs a maintainer's own approval at its exact head, never an agent's: an
approving review from a maintainer on no side that authored or committed to it,
or, on a pull request from that maintainer's own account, a comment the
maintainer posts in person that approves the head by its full commit SHA.

### Required checks

A PR needs these checks to pass before it can be queued, and again on its merge
group before it merges:

- `repository integrity` (CI): the deterministic repository checks.
- `build` (CI): the Lean build and its policy checks.
- `check the graph` (CI): `autoform check` on the graph as committed, and the
  card move ledger's integrity as the merge commit or merge group combines it,
  against the commit it was made from, with `scripts/card_moves.py check`,
  which reads the ledger's files and Git tree-entry metadata (names, modes and
  types) for regular roadmap `README.md` files, not page contents, and nothing
  else: it fails on rows that break a rule among them, an edited
  frozen file, an edited, renamed or deleted merged fragment, or new fragments
  that interact ([Move ledger](docs/cards.md#move-ledger)). What needs the
  rest of the tree is not required: whether each move ends at a live page of
  its article is the site build's ledger step's, and whether every move since
  the base has its row is `check the cards`'s.
- `source-diagnostics` (Source diagnostics).
- `guard` (Bump guard): the Lean and Mathlib pin check. On a merge group it
  checks a pin change again against the queue's base. It also checks that the
  author of the PR, and on a merge group of every PR in it, has signed the CLA:
  the CLA app's `CLA Signed` label, or a successful `Meta CLA Check` of that
  app on the head merged.

[How the checks run](docs/contributing/merging.md#how-the-checks-run) says
which workflows report them, when CI skips some of them, and what the
advisory checks do.

## Lean and Mathlib bumps

Lean, Mathlib, CSLib and Physlib move together to the next final release that
all of them have tagged, and `guard` checks the pins. A bump touches many files
and starts CI from an empty cache, so it follows its own routine, described in
[docs/BUMPS.md](docs/BUMPS.md): one owner keeps the bump branch close to `main`
with `scripts/bump/bump_branch.py`, warms CI's cache with `bump-cache.yml` right
before queueing it, and queues it at the front of the queue at a quiet hour. If
the queue removes your PR just after a bump, merge `main`, fix the PR on the new
toolchain, and queue it again.

## Contributor License Agreement ("CLA")
In order to accept your pull request, we need you to submit a CLA. You only need
to do this once to work on any of Meta's open source projects.

Complete your CLA here: <https://code.facebook.com/cla>

The required check `guard` fails until the CLA app has marked your pull request
as signed; its label then runs the check again.

## Issues
We use GitHub issues to track public bugs and the work listed under
[Ways to help](#ways-to-help). For a page problem or a target, use its issue
form. For a bug, please ensure your description is clear and has sufficient
instructions to be able to reproduce it.

Meta has a [bounty program](https://bugbounty.meta.com/) for the safe
disclosure of security bugs. In those cases, please go through the process
outlined on that page and do not file a public issue.

## Coding Style
Lean code follows the
[Mathlib style guide](https://leanprover-community.github.io/contribute/style.html).
`lakefile.toml` turns on Mathlib's standard linter set
(`linter.mathlibStandardSet`) for the five production libraries, minus the
linters it turns off by name, and turns the set off for the four test
libraries. `PhyslibExt` also follows Physlib's conventions
([Library roles](docs/contributing/reviewing.md#library-roles)).

## Copyright headers
Every Lean file starts with the Meta header:

```lean
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
```

Code from another project keeps that project's copyright notice:

* A file that is mostly copied from another project starts with that project's
  copyright and license header instead (for example, the Apache 2.0 header of
  Formal Conjectures, or the header of the Mathlib file it copies).
* A mostly original file that adapts code from another project keeps the Meta
  header and adds a second block naming each source file, its copyright holder,
  license and authors, for the adapted portions only:

```lean
/-
Portions of this file are adapted from:

`Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean` (Mathlib):
Copyright (c) 2018 Chris Hughes. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne
-/
```

CI checks every tracked Lean file with `scripts/check_copyright.py --all` (part of
`scripts/check.sh preflight`); `scripts/check_copyright.py --fix FILE...` adds the
Meta header to files that have none.

## License
By contributing to ATLAS, you agree that your contributions will be licensed
under the LICENSE file in the root directory of this source tree.
