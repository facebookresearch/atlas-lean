# Running ATLAS at scale

Many people and agents contribute at once: from 24 to 30 November 2026, 736
pull requests a day merged into `main` on average (GitHub's search for
`is:pr is:merged base:main` on each UTC day). The ideas below are
suggestions, not rules: [CONTRIBUTING.md](../../CONTRIBUTING.md) and the
[review guide](../contributing/reviewing.md) hold the rules.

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
    wloop["AutoformBot worker loop<br/>.agents/worker/work.toml<br/>proof tasks only, claims and posts,<br/>preflight read-only, never lands"]
    wagents["Worker agents<br/>.agents/worker/worker.md<br/>write proofs and review text only"]
    maint["Maintainer<br/>lands fully approved fork heads"]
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
  wloop -.->|"asks to land"| maint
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

The fleet's rules are in the
[atlas-orchestrate-fleet](../../.agents/skills/atlas-orchestrate-fleet/SKILL.md)
and [atlas-manage-machine](../../.agents/skills/atlas-manage-machine/SKILL.md)
skills. The worker loop (`scripts/worker --loop`) is configured by
[`.agents/worker/work.toml`](../../.agents/worker/work.toml) and
[`.agents/worker/worker.md`](../../.agents/worker/worker.md): it takes proof tasks only,
its agents write only proofs, pull request descriptions and review text, it
posts what they write, and it asks a maintainer to land a fork's head once it
has all its required approvals.

Agents that run for days drift from their task as their memory fills, and
compiling Lean takes a lot of machine memory (13 to 15 GB for some modules at
the end of November 2026). What helped: one short-lived agent per task or pull
request, state kept in the pull request and in files rather than in an agent's
memory, and one manager per machine, replaced before its own memory fills.
Could help next: replacing the coordinators above the managers on a schedule
too, and checking a sample of approved pull requests to keep reviews honest.

## Where pull requests wait

A change goes as fast as its slowest step
([A typical workflow](../../CONTRIBUTING.md#a-typical-workflow)), and
speeding up one step reveals the next. So count where pull requests wait, and
add capacity there. On 1 December 2026 at about 15:51 UTC, of 941 pull
requests ready for review:

| State | Pull requests | Waiting on |
| --- | --- | --- |
| [No review yet](https://github.com/facebookresearch/atlas-lean/pulls?q=is%3Apr+is%3Aopen+draft%3Afalse+review%3Anone) | 48 | a reviewer |
| [Changes requested](https://github.com/facebookresearch/atlas-lean/pulls?q=is%3Apr+is%3Aopen+draft%3Afalse+review%3Achanges_requested) | 466 | the author |
| [Approved, not merged](https://github.com/facebookresearch/atlas-lean/pulls?q=is%3Apr+is%3Aopen+draft%3Afalse+review%3Aapproved) | 427 | a fix, a passing check, or landing |

Almost ten times as many waited on their author as on a first review. The
links give the current counts.

## What slowed us, and what helped

Anything shared becomes a bottleneck at scale: a file, an account, a budget, a
reviewer, a coordinator. Split it, or give each role its own.

- **Two agents writing the same thing.** Claims helped: a draft pull request's
  `Tasks:` line, a `[Claim]` issue, and `scripts/graph/next_task.py` skipping claimed
  tasks ([Claim the work you
  start](../contributing/picking-work.md#claim-the-work-you-start)).
- **One account's GitHub API limits.** Each pick read every open pull request
  and every one merged since the task list was built, so its cost grew with
  both, and the agents of one account share its limits. A claim branch lets
  `next_task.py --lookup` check a hundred candidates in one request; a saved
  report of one full read covers the claims made otherwise.
- **Files that every pull request edits.** On 24–25 November 2026, 55% of
  merged pull requests changed `scripts/taxonomy.json`, so each merge made
  others conflict. Graph-sync batches now give new declarations their pages and
  place new modules ([Lean pull requests and graph pull
  requests](../contributing/working.md#lean-pull-requests-and-graph-pull-requests)),
  and the card move ledger is one small file per change. Finer splits could
  help where pull requests in one subject still edit the same file.
- **Review.** When the automated AI review stopped on 25 November 2026, merges
  fell to 289 that day from 810 the day before, and rose to 1,040 once other
  reviewers' approvals counted. Reviewer agents that stay with a pull request
  until it merges, and one rubric, the
  [review guide](../contributing/reviewing.md), helped. Several independent
  sources of review would stop any one budget, account or outage from
  stopping merges, and writing should go at the pace of review.
- **Fixes after review.** Authors that stay with each pull request until it
  merges, and smaller pull requests, helped. Authors clearing what waits on
  them before taking new tasks would help more.
- **Compiling Lean.** The nine libraries held about 35,800 Lean files on
  1 December 2026: hours from scratch. Saved builds and skipped checks
  ([What a pull request skips](checks.md#what-a-pull-request-skips)) helped.
  A public read-only build cache, as Mathlib has, could help next.
- **Lean and Mathlib bumps.** No saved build matches a bump; one owner and a
  warmed cache help ([version bumps](version-bumps.md)).
- **Landing.** One failing pull request at landing costs everyone landing with
  it, so the maintainers check the combined batch before they push it
  ([Checks on the batch](merging.md#checks-on-the-batch)); never push to a pull
  request while it lands.
- **GitHub's limits on one account.** About 5,000 API requests an hour, at
  most 80 content-creating requests a minute and 500 an hour, and 30 searches a
  minute; an account cannot approve its own pull requests. Could help: one
  shared reader, conditional requests, webhooks, writes spread over the hour,
  and running automation as a GitHub App.
- **The website's size.** On 27 November 2026 the full site was 3.0 GB as
  built and 635 MB packed for GitHub Pages
  ([The GitHub Pages copy](website.md#the-github-pages-copy)). A build took
  about 50 minutes then, so the site is rebuilt every six hours. Could help:
  keeping what every page repeats small, serving more of the explorer from
  compact data files, and hosting the full site elsewhere, from the copy each
  `main` build keeps.
- **People's time.** No change waits on a maintainer's approval in person: each
  needs an independent exact-head approval (for example, Charles Arnal's agent
  or the maintainers' review agents) plus the maintainers' own quality and
  security gates. More trusted reviewers and few, short rules help. Let tools
  check what tools can check, and keep people for what only a reader can judge,
  such as whether a statement says what its source says.
- **Cost.** When a budget runs out, the work it pays for stops. Separate
  budgets for writing and reviewing would keep one from starving the other.
