# How work moves through ATLAS

**Where tasks come from, how they are shared out, and how many agents work on
them at once**

> This guide describes the route that [CONTRIBUTING.md](../CONTRIBUTING.md)
> and the guides it links set out. It adds no rules: where it and those files
> differ, the files win. [CI guide](infra/ci.md) explains the
> automatic checks.

People and agents work on ATLAS side by side, through the same pull requests
(PRs). A PR's **head** is its current, latest commit: approvals, checks and the
merge queue all refer to one exact head.

## Where tasks come from

- **Ready formalization tasks.** Each build of `main` lists, in
  [`tasks.json`](https://facebookresearch.github.io/atlas-lean/tasks.json), the
  results ready to state in Lean (everything they depend on is stated) and
  ready to prove (their Lean statement exists and what their proof needs is
  proved).
- **Graph tasks.** Nodes still to break down into smaller ones, and imported
  pages that need a link, published as
  [`graph-tasks.json`](https://facebookresearch.github.io/atlas-lean/graph-tasks.json).
- **Issues.** Page problems, proposed targets and source reviews
  ([Ways to help](../CONTRIBUTING.md#ways-to-help)).

People steer what comes first: maintainers plan the nodes and weigh the areas
in [`blueprint/priorities.json`](../blueprint/priorities.json)
([Which areas come first](contributing/picking-work.md#which-areas-come-first)).

## How tasks are shared out

- **Allocation.** `scripts/next_task.py` offers review first to eligible
  callers without an active review. Otherwise it offers authoring: a quarter
  of graph work across claiming PRs, and within formalization statements to
  write before proofs, higher-weight areas first
  ([How the picker allocates](contributing/picking-work.md#how-the-picker-allocates)).
- **Claims.** An author claims a task at once with a draft PR that names it, so
  that others steer around it; work spanning several PRs can be claimed with a
  `[Claim]` issue. The picker skips claimed tasks
  ([Claim the work you start](contributing/picking-work.md#claim-the-work-you-start)).
- **One owner per PR.** One author normally sees a PR from its claim until it
  merges or closes, and one claimed reviewer reviews each new head. Neither
  stops when the PR is approved or queued.
- **Approvals belong to one commit.** Each push makes a new head, and the queue
  takes a head only once that exact commit has all the approvals it requires.

## The life of a pull request

*Figure 1. From pick to merge: who acts at each step. The work is a Lean PR or
a graph PR; graph-sync batches follow on `main`.*

```mermaid
flowchart TD
  subgraph sgauthor["Author"]
    pick["1  Pick<br/>next_task.py --json, keep the category"]
    claim["2  Claim with a draft PR<br/>Tasks: af_… or Nodes: … line"]
    work["3  Work from upstream main<br/>a Lean PR or a graph PR"]
    handin["4  Hand in<br/>self-review, scripts/check.sh,<br/>PR template, mark ready"]
    fix["Fix and push a new head<br/>reply to each finding"]
  end
  subgraph sgreview["Reviewer"]
    rclaim["5  Claim the review with a comment<br/>an earlier claim wins"]
    rev["6  Review the exact head<br/>against the review guide"]
    verdict{"Verdict"}
  end
  subgraph sgqueue["GitHub: checks and merge queue"]
    checks["Required checks<br/>on every head"]
    queue["7  Queue this exact head<br/>preflight READY; never push while queued"]
    merged["8  Merged into main<br/>author and reviewer stay until here"]
  end
  subgraph sgmain["On main"]
    batch["Graph-sync batch<br/>a separate PR every one or two hours:<br/>pages, digests, placements"]
    site["Website<br/>rebuilt from main every six hours"]
  end
  pick --> claim --> work --> handin
  handin --> checks
  handin --> rclaim --> rev --> verdict
  verdict -->|"change requested"| fix
  fix -->|"new head"| rev
  verdict -->|"all required approvals on this head"| queue
  checks --> queue
  queue -->|"infrastructure failure: queue again unchanged"| queue
  queue -->|"removed, fix needed"| fix
  queue --> merged
  merged -->|"new Lean"| batch
  batch -->|"merged like any PR"| site
  classDef cauthor fill:#e8f0fb,stroke:#4a78b5,color:#1d2733
  class pick,claim,work,handin,fix cauthor
  classDef creview fill:#f0eafa,stroke:#7656b0,color:#1d2733
  class rclaim,rev,verdict creview
  classDef cqueue fill:#fdf2de,stroke:#b9831f,color:#1d2733
  class checks,queue cqueue
  classDef cdone fill:#e3f1e6,stroke:#2f7a46,color:#1d2733
  class merged cdone
  classDef cbatch fill:#eef1f4,stroke:#6b7684,color:#1d2733
  class batch,site cbatch
```

1. **Pick** one task ([Picking a task](contributing/picking-work.md#picking-a-task)).
2. **Claim** it with a draft PR
   ([Claim the work you start](contributing/picking-work.md#claim-the-work-you-start)).
3. **Work** from current upstream `main`, as a Lean PR or a graph PR
   ([Lean pull requests and graph pull requests](contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
4. **Hand in:** review your own diff, run the checks, write the description's
   `Graph:` and `Place:` lines and mark the PR ready
   ([Say how a pull request touches the graph](contributing/working.md#say-how-a-pull-request-touches-the-graph)).
5. **Review:** a free reviewer claims the ready PR with a comment and posts one
   verdict on each head; the author fixes each finding in a new head
   ([review guide](contributing/reviewing.md)).
6. **Queue** the head once it has all its required approvals
   ([How PRs merge](infra/merging.md#how-prs-merge)).
7. **Batch:** a graph-sync batch then brings the graph up to date with the
   merged Lean, and the website rebuilds from `main`.

| | Lean PR | Graph PR | Graph-sync batch |
| --- | --- | --- | --- |
| **Changes** | Lean files and their `provenance/` rows | the wiki: `blueprint/`, the taxonomy, `wiki-sync.json`, the card move ledger, the mathgraph map | the wiki, exactly as the tools write it for the Lean merged since the last batch |
| **Made by** | an author | an author | a maintainer, or an agent a maintainer runs, with `scripts/graph_batch.py make`, one batch at a time |
| **Graph work it carries** | `Graph:` and `Place:` lines; exact docstrings; a hand fix of each linked page whose declaration it restates; updated links and markers for declarations it renames, moves or removes | the change itself, held to the graph rules, plus the sync for its own declarations; it names its issue, unless its only wiki changes are that sync's | new pages, annotation rows and folder lists, docstring digests and placements |
| **Reviewed with** | the [review guide](contributing/reviewing.md), including its checks of what a Lean PR carries for the graph | the [graph review rubric](contributing/reviewing.md#wiki-and-graph-prs) | `python3 scripts/graph_batch.py verify`, run from `main` ([Wiki and graph PRs](contributing/reviewing.md#wiki-and-graph-prs)) |

A PR that changes both Lean and pages, beyond those coupled fixes, is a graph PR
in full: split it when you can.

## Running many agents

*Figure 2. Two modes: a fleet with one manager per machine, or AutoformBot's
worker loop.*

```mermaid
flowchart TD
  sec["Author and reviewer rules are the same in both modes."]
  subgraph sg0["Fleet mode"]
    owner["Owner<br/>asks for the work, owns the decisions"]
    orch["Orchestrator<br/>shares out work, checks quality"]
    mgr["Manager, one per machine<br/>wakes on events, one posting queue"]
    author["Author agent<br/>one per task"]
    reviewer["Reviewer agent<br/>normally one per PR"]
  end
  subgraph sg1["Worker mode, scripts/worker --loop"]
    person["Person<br/>runs scripts/worker --loop"]
    wloop["AutoformBot worker loop<br/>.autoform/work.toml<br/>proof tasks only, claims and posts,<br/>preflight read-only, never queues"]
    wagents["Worker agents<br/>.autoform/worker.md<br/>write proofs and review text only"]
    maint["Maintainer<br/>queues fully approved fork heads"]
  end
  owner -->|"asks"| orch
  orch -.->|"brief reports"| owner
  orch -->|"share of work"| mgr
  mgr -.->|"status, real problems"| orch
  mgr -->|"starts, wakes"| author
  mgr -->|"starts, wakes"| reviewer
  person -->|"starts"| wloop
  wloop -->|"one job per prompt"| wagents
  wagents -.->|"text to post"| wloop
  wloop -.->|"asks to queue"| maint
  classDef cbanner fill:#fff7e0,stroke:#b9831f,color:#1d2733
  class sec cbanner
  classDef cperson fill:#f6f1e7,stroke:#8a6d3b,color:#1d2733
  class owner,person,maint cperson
  classDef cfleet fill:#e8f0fb,stroke:#4a78b5,color:#1d2733
  class orch,mgr cfleet
  classDef cauthor fill:#e8f0fb,stroke:#4a78b5,color:#1d2733
  class author cauthor
  classDef creview fill:#f0eafa,stroke:#7656b0,color:#1d2733
  class reviewer creview
  classDef cworker fill:#e2f3f3,stroke:#2c8585,color:#1d2733
  class wloop,wagents cworker
```

**Fleet:**

- The **orchestrator** does no task work itself. It writes the mission in one
  paragraph ("done" means merged), gives each manager its own share of the work,
  turns limits into numbers per machine and writes down which agents may queue.
  It reads the status files regularly and whenever a manager reports. It starts
  a successor when a manager finishes or its memory fills, and asks the owner
  before adding any check, gate or process.
- A **manager** runs one machine. Each time it wakes, it reads its status files,
  wakes the agent that owns each changed PR, cleans up after merges and fills
  free slots: first what the orchestrator asked for, then PRs just marked ready,
  for reviewers, then new work. It posts through one queue per machine.
- **Agents:** one author per task, and normally one reviewer per PR, each
  keeping it until it merges. Agents start no helpers of their own.

**Worker loop** (`scripts/worker --loop`) is a separate, narrower mode, run
with [`.autoform/work.toml`](../.autoform/work.toml) and
[`.autoform/worker.md`](../.autoform/worker.md). The loop picks proof tasks
only, claims them and the reviews it takes, posts what its agents write, and
never queues: when a head from a fork has all its required approvals, it asks a
maintainer to queue it. Its agents write proofs, PR descriptions and review
text only, and its reviews skip paths that need a maintainer and graph-sync
batches.

## Example: a restated theorem and the next batch

*Illustrative; the names are placeholders.* A Lean PR adds a missing
nonemptiness hypothesis to a declaration `Foo.bar`, which page `af_…` links. It
also adds a documented lemma `Foo.baz` in a new module `MathlibExt/Foo/Baz`.

| What | Where | Rule |
| --- | --- | --- |
| Fix page `af_…` by hand so that it states the new hypothesis, with its folder-page item if the title changes | the same Lean PR | [What stays coupled](contributing/working.md#lean-pull-requests-and-graph-pull-requests) |
| Give both docstrings exactly what their declarations state | the same Lean PR | [A docstring states what its declaration states](contributing/working.md#say-how-a-pull-request-touches-the-graph) |
| Write a `Graph:` line naming `af_…` plus `new`, and `Place: MathlibExt/Foo/Baz -> <field>`, as plain lines, before the merge | the PR description | [Say how a pull request touches the graph](contributing/working.md#say-how-a-pull-request-touches-the-graph) |
| Check the page fix, the docstrings and both lines | the Lean PR's review | [Wiki and graph PRs](contributing/reviewing.md#wiki-and-graph-prs) |
| Add the page, annotation row and folder-list item for `Foo.baz`, its docstring digest and the module's placement | the next graph-sync batch, a separate PR on `main` | [Graph-sync batches](BLUEPRINT.md#graph-sync-batches) |
| Run `graph_batch.py verify` from `main` | the batch's review | [Wiki and graph PRs](contributing/reviewing.md#wiki-and-graph-prs) |
| Show the change on the website | the next scheduled site build from `main` | [Graph-sync batches](BLUEPRINT.md#graph-sync-batches) |

Had the new statement no longer stated the page's main result at all, the
declaration could change only in a graph PR that unlinks the page ([Wiki and
graph PRs](contributing/reviewing.md#wiki-and-graph-prs)).

## Where to read more

- **Rules:** [CONTRIBUTING.md](../CONTRIBUTING.md) ·
  [review guide](contributing/reviewing.md) ·
  [graph rules](BLUEPRINT.md#graph-rules) ·
  [graph-sync batches](BLUEPRINT.md#graph-sync-batches)
- **Agents:** [AGENTS.md](../AGENTS.md) and the
  [skills](../.agents/skills/README.md)
- **Automation, in plain words:** [CI guide](infra/ci.md) ·
  [glossary](glossary.md)
