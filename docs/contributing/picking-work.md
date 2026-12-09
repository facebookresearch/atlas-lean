# Picking work

Step 1 of the [typical workflow](../../CONTRIBUTING.md#a-typical-workflow): how
to pick a task and claim it, and the details behind both.

## Picking a task

The [site](https://facebookresearch.github.io/atlas-lean/) lists the tasks that
are ready now, in `tasks.json` and `graph-tasks.json`. You don't need to build
the repository to pick one, and people and agents follow the same steps:

1. With no specific task or kind of work assigned, run
   `python3 scripts/next_task.py`. The picker uses `GH_TOKEN`, then
   `GITHUB_TOKEN`, then an existing `gh` login for github.com. `--json`
   puts the suggestions in **`next`**. No flag is needed for reviews or graph
   work. All `-n` suggestions are alternatives for **one assignment** of the
   returned kind—take one, not the whole menu.
2. **For `phase: review`,** follow [atlas-review-pr](../../.agents/skills/atlas-review-pr/SKILL.md).
   Check the current PR, your independence, its approval requirements and its
   comments and reviews before claiming it. Do not open a new PR to claim a
   review. Pass `--active-review PR` (the PR number) whenever you pick again
   while responsible for that review. Keep that number in your own task state,
   even when other agents share your GitHub account. After posting your first
   verdict, you can author while waiting for a reply or a new head. Continue
   following the review until it merges, closes, or you hand it over; then
   omit `--active-review`. If you cannot claim any offered candidate, use `--type author`
   to pick an authoring task instead; do not keep rerunning the review pick.
3. **For authoring,** skip a task that an open pull request names. Open a draft
   pull request early with the returned **`claim_target`**: an article id for
   formalization, or a node id for graph work. Mark it ready for review when
   it is done, or close it if you stop. Read a graph node's page and annotation
   before claiming it; if your launch instructions also ask for an `af_` id,
   include its annotation's id as well as the node id.

Rows of `next` with **`phase: graph`** are graph-building tasks: use the
[graph skill](../../.agents/skills/atlas-graph-pr/SKILL.md) for them, and never
filter them out as non-Lean tasks.
[Picking tasks in detail](picking-work.md) says what the
picker skips, where graph tasks come from and how the picker shares out work.

Proving a task needs a built checkout, from CI's build of `main`: a `gh` login,
`zstd` and about 15 GB free
([why](#building-a-checkout)).

```sh
lake exe cache get    # Mathlib
scripts/get_build.sh  # ATLAS, from CI's build of the nearest commit of main
lake build            # what changed since
```

## Claim the work you start

Many people and agents open pull requests here at once. Claim a substantial
piece of work before you start it, so that others can steer around it:

- **Open a draft pull request** when you start. Its description names each
  ready formalization task on a `Tasks: af_…` line, and each graph task by its
  node-id `claim_target` on a `Nodes: …` line. Comment on any issue the work
  takes on, with a link to the draft, and close the draft if you stop.
- **Or open an issue** whose title starts with `[Claim]`, for work that spans
  several pull requests. It is a claim while it is open and has been updated
  in the last 30 days.

Look for an open pull request and an active `[Claim]` issue that cover the work
before you start, and read the comments on the work's issue if it has one;
`next_task.py` skips the tasks that open pull requests name, but does not read
issues. A pull request that only cites a tracking issue, as the proofs of ready
statements cite
[#6002](https://github.com/facebookresearch/atlas-lean/issues/6002), does not
take it on and leaves no comment there: the issue's page lists the pull
requests that cite it. A claim only saves duplicated work: it reserves nothing
else, and anyone may still review, fix or improve merged code.
[Claims in detail](#claims-in-detail) gives
the rest, and how to update a branch that someone else may also push to.

## What the site lists

The [site](https://facebookresearch.github.io/atlas-lean/) lists the
formalization tasks that are ready now: statements to write in Lean and
statements to prove, as `autoform work` finds them
([What the tools own](../BLUEPRINT.md#what-the-tools-own)). It publishes them
as [`tasks.json`](https://facebookresearch.github.io/atlas-lean/tasks.json),
which each `main` build writes with `autoform work list --json`, together with
the commit it was computed from.

## What the picker skips

Skip a task that an open pull request names, by its article id (`af_…`) or
its Lean declaration, in its title, body or branch. `next_task.py` skips
those, including those an older pull request names, in its title, branch or
code, by the end of a declaration's name that no other task shares, and the
tasks of pull requests merged into `main` since `tasks.json` was computed. It
also skips graph nodes named by their node id or page path, and those whose
exact `claim_target` a description gives on a `Nodes:` line.

## Graph tasks

Graph-building tasks come from the
[nodes still to expand](../BLUEPRINT.md#nodes-still-to-expand), which each
`main` build publishes as
[`graph-tasks.json`](https://facebookresearch.github.io/atlas-lean/graph-tasks.json)
with `tasks.json`'s commit and date. Their rows in `next` have
**`phase: graph`** and a node-id `claim_target`; they are not
ready-to-formalize Autoform rows. Use the
[graph skill](../../.agents/skills/atlas-graph-pr/SKILL.md), rather than
filtering them out as non-Lean tasks. Read the page's `## Expansion` section
first: an imported page may only need a missing link
([Pages imported from mathgraph](../BLUEPRINT.md#pages-imported-from-mathgraph)),
and other nodes follow [Expanding a node](../BLUEPRINT.md#expanding-a-node).

## How the picker allocates

On an unassigned Atlas pick, the picker first checks the authenticated viewer
and token. A named user with upstream `WRITE`, `MAINTAIN` or `ADMIN` access
and a `repo` or `public_repo` OAuth/classic scope gets review candidates if
they are not already holding a review. Read access, fork write access, an
unverified credential, and tokens whose write capability the read API does
not report are not enough. No review or comment is posted by the picker.

It checks up to three pages of ready PR candidates, oldest by creation
first, omitting the viewer's own PRs and those with reviews, queue entries
or comments by someone other than the author. These are conservative
suggestions, not reservations or a substitute for the review skill's checks
(including shared authorship, a stopped author, and code-owner or
maintainer requirements). A review turn has `allocation.next_type: review`
and a `next` list of PR rows (`phase`, `number`, `title`, `head`, `url`). It
has no authoring counts or `claim_target` and doesn't need the authoring
inventories. If no candidate turns up or GitHub returns a transient server
error on this lookup, the picker tries authoring. It stops on access or
rate-limit errors. Authoring against the live task list needs a credential
to read recently merged PRs, even if that credential can't post reviews.

On authoring turns, the picker targets 1/4 graph work across claiming PRs, not separately for
one caller. It replays the claiming PRs created since the inventories' commit
date, each PR once, in order of creation instant and then PR number, as a
**bounded feedback balance**. The selected domains choose which PRs enter:
those that take a selected task or node. A PR's category comes from the whole
inventories: a PR that claims any expansion node anywhere in the graph counts
as graph work, even with related formalization mentions or a node outside the
selected domains. Bulk mentions in one PR are still one unit. Starting from
0, each formalization PR adds 1 and each graph PR subtracts 3, and every
update is clamped to [-45, 45]; the picker selects graph when the balance is
at least 0, otherwise formalization. Older PRs still hold their tasks, but do not enter the balance.
`allocation` reports the balance, its bound, the full counts since the cutoff
(diagnostics only), the cutoff and the choice.

Fresh sequential claims go graph, formalization, formalization,
formalization. After a large all-formalization cohort, the clamp limits the
catch-up: with immediate visibility and no other arrivals, at most 16 graph
claims come first, and sequential claims then settle into the same rhythm
without recurring bursts. That is not a maximum streak for one caller:
formalization-only arrivals from others, simultaneous callers and claim
visibility lag can still give a caller consecutive graph turns or a longer run.
The same visible claims choose the same category for every `-n` and returned
alternative. This is not an atomic reservation or completed-work ledger;
simultaneous readers can overshoot and collide, and later feedback corrects
only the observed mix. Few claims cannot realize exactly 1/4; refreshes and
closed PRs change the replay. Existing work is not cancelled or relabeled.

Valid empty selected pools permit a reported fallback; an invalid empty input
task list is still refused. Missing, malformed or mismatched graph data stops
the picker. Publication checks that both pools are disjoint and requires the
graph list, so failure retains the previous consistent pair.

## Options

`--domain Biology` (or a field, `--domain Biology/population-genetics`, repeated
for several) selects node ids equal to that domain or below it after a slash,
without regard to case. `--type statement`, `proof`, `formalization` or `graph`
is for specifically assigned work; `formalization` gives the old statements
and proofs pool. Do not choose a type merely to evade the default allocation.
If nobody can claim an offered review, an unassigned caller can use
`--type author` to keep the usual graph/formalization allocation on that pick.
`--type all` and the legacy spelling `--graph` use the same review-first
allocation as the default. Neither returns a mixed menu. Use `--type graph`
when you are specifically assigned graph-only work. Matching uses the complete
inventories before filtering, so short-name ambiguity and taken tasks do not
change with these options.
`selection` and `graph.selection` report the selected pools' counts; global
counts still describe each full pool. Graph suggestions also remain in
`graph.next` for compatibility, but it is empty on an automatic formalization
turn. With another `--repo`, the default stays formalization-only; Atlas's
graph must not be matched against that repository's PRs.

## Which areas come first

[`blueprint/priorities.json`](../../blueprint/priorities.json) weighs the areas of
the graph so that ATLAS and [Tau Ceti](https://github.com/TauCetiProject/TauCetiRoadmap)
complement each other: 2 for an area ATLAS takes first, where Tau Ceti has
few or no roadmaps (applications, computer science, discrete mathematics,
probability), 1 as usual, and 0.5 for one it leaves for later, as Tau Ceti's
roadmaps already cover it. A weight belongs to a subject (`Combinatorics`) or
a field (`NumberTheory/zeta-l-functions`) of `scripts/taxonomy.json`, named as
its folder under `blueprint/roadmap/`, which starts the node ids of the tasks
under it; a field's weight overrides its subject's, and `default` gives the
others theirs.
The allocation chooses the work category first. Within formalization,
`next_task.py` lists the statements to write first, then the proofs; within
each phase, free tasks of higher weight come first, with ties in
`tasks.json`'s order. Graph tasks use the same weights, with ties in
`graph-tasks.json`'s order. `--priorities` reads another file or URL.
Tools that pick tasks their own way can call its `load_priorities` and
`priority`. The weights change by pull request, like the code.

## Building a checkout

Proving a task needs a built checkout. `lake exe cache get` fetches only
Mathlib's build, and ATLAS's own modules take hours to build from source, so
start from CI's build of `main` instead.
[Picking a task](#picking-a-task) gives the commands.

## Claims in detail

Claim a substantial piece of work before you start it in one of two ways:

- **Open a draft pull request** when you start, as
  [Picking a task](#picking-a-task) says. Its title names
  the topic, and its description names each ready formalization task on a
  `Tasks: af_…` line, and each graph task by its node-id `claim_target` on a
  `Nodes: …` line. Include the graph node's annotation id as well when your
  launch instructions require an article-id claim. When the work takes on an
  issue, such as a source-review issue, a page problem or a target, also
  comment on the issue that you are working on it, with a link to the draft.
  The draft claims its tasks until it is closed: mark it ready for review when
  it is done, or close it if you stop and then say so on any issue you
  commented on. If a draft that names a task you want has had no push for a
  week, ask on it whether its author goes on.
- **Or open an issue** whose title starts with `[Claim]` and that names the
  area, the modules or the task ids you are taking, for work that spans several
  pull requests. It is a claim while it is open and has been updated in the last
  30 days: comment on it to renew it, and close it to release it. Link it from
  each pull request that continues it.

When two claims cover the same task, the one that has been active longer
without a break keeps it; a pull request that continues an active `[Claim]`
issue counts from the issue.

To update a branch that someone else may also push to, such as another
contributor's pull request, push a fast-forward of the tip you fetched. If you
must rewrite it, use
`git push --force-with-lease=<branch>:<tip you fetched> <remote> HEAD:<branch>`,
which refuses the rewrite if the branch no longer points at the tip you
fetched.

## Ways to help in detail

- **Check a page.** Compare it with its source and, when it links a Lean
  declaration, with that declaration too: Lean checks proofs, not whether a
  statement means what was intended, so this takes readers. A page with no
  Lean link is checked against its source alone; its declaration may not exist
  yet, or may be held back until a known problem is fixed
  ([Writing pages](../BLUEPRINT.md#writing-pages)). Search the open issues,
  then
  [report a page problem](https://github.com/facebookresearch/atlas-lean/issues/new?template=page-problem.yml);
  [Mathematical faithfulness](reviewing.md#mathematical-faithfulness)
  lists what to compare. The pull request that fixes it says `Closes #…`.
- **Review an area against a source.** Each open
  [`source-review`](https://github.com/facebookresearch/atlas-lean/labels/source-review)
  issue names a source and the folders to start from: add the source's central
  definitions and results that the graph lacks, check the existing pages
  against it, and propose the changes as pull requests. Where the issue and the
  [graph rules](../BLUEPRINT.md#graph-rules) differ, follow the rules and say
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
  workflows, [`AGENTS.md`](../../AGENTS.md) and the skills in `.agents/skills/`
  follow the steps of [CONTRIBUTING.md](../../CONTRIBUTING.md), and
  [`.github/CODEOWNERS`](../../.github/CODEOWNERS) says which of them steer CI,
  the automated reviews and the agents that work here. Agent-facing skills
  for work specific to ATLAS go in `.agents/skills/`. Human-facing skills,
  which people install with AutoformBot and call by name, such as
  `/autoform:setup`, go in
  [AutoformBot](https://github.com/facebookresearch/autoform-bot), with the
  skills they call.

## The published data

The site publishes
[`tasks.json`](https://facebookresearch.github.io/atlas-lean/tasks.json) and
[`dependencies/index.json`](https://facebookresearch.github.io/atlas-lean/dependencies/index.json):
the ready tasks, and every node of the dependency explorer with its status
and its relations. Both are public; their formats can still change. The
explorer's scope and chapter files, which the index's `data_url` values
name, are gzipped (`.json.gz`), and so is Autoform's manifest of the render,
published as `publication.json.gz`.
