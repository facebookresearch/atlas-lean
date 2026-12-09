# How work moves through ATLAS

People and agents work on ATLAS side by side, through the same pull requests.
A pull request's **head** is its latest commit: approvals and checks refer to
one exact head. This guide draws the route that
[CONTRIBUTING.md](../CONTRIBUTING.md) sets out; where they differ,
CONTRIBUTING.md and the guides it links win.

*Figure 1. From pick to merge: who acts at each step. The work is a Lean pull
request or a graph pull request; graph-sync batches follow on `main`.*

```mermaid
flowchart TD
  subgraph sgauthor["Author"]
    pick["1  Pick<br/>next_task.py --json, keep the category"]
    claim["2  Claim with a draft PR<br/>Tasks: af_… or Nodes: … line"]
    work["3  Work from upstream main<br/>a Lean PR or a graph PR"]
    handin["4  Hand in<br/>scripts/check.sh,<br/>PR template, mark ready"]
    fix["Fix and push a new head<br/>reply to each finding"]
  end
  subgraph sgreview["Reviewer"]
    rclaim["5  Claim the review with a comment<br/>an earlier claim wins"]
    rev["6  Review the exact head<br/>against the review guide"]
    verdict{"Verdict"}
  end
  subgraph sgland["Checks and landing"]
    checks["Required checks<br/>on every head"]
    land["7  Land this exact head<br/>through the current landing route"]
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
  verdict -->|"all required approvals on this head"| land
  checks --> land
  land -->|"fix needed"| fix
  land --> merged
  merged -->|"new Lean"| batch
  batch -->|"merged like any PR"| site
  classDef cauthor fill:#e8f0fb,stroke:#4a78b5,color:#1d2733
  class pick,claim,work,handin,fix cauthor
  classDef creview fill:#f0eafa,stroke:#7656b0,color:#1d2733
  class rclaim,rev,verdict creview
  classDef cland fill:#fdf2de,stroke:#b9831f,color:#1d2733
  class checks,land cland
  classDef cdone fill:#e3f1e6,stroke:#2f7a46,color:#1d2733
  class merged cdone
  classDef cbatch fill:#eef1f4,stroke:#6b7684,color:#1d2733
  class batch,site cbatch
```

1. **Pick** one task
   ([Picking a task](contributing/picking-work.md#picking-a-task)).
2. **Claim** it with a draft pull request
   ([Claim the work you start](contributing/picking-work.md#claim-the-work-you-start)).
3. **Work** from current upstream `main`, as a Lean pull request or a graph
   pull request
   ([Lean pull requests and graph pull requests](contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
4. **Hand in:** run the checks, write the description's `Graph:` and `Place:`
   lines and mark the pull request ready
   ([Say how a pull request touches the graph](contributing/working.md#say-how-a-pull-request-touches-the-graph)).
5. **Review:** a free reviewer claims the ready pull request with a comment
   and posts one verdict on each head; the author fixes each finding in a new
   head ([review guide](contributing/reviewing.md)).
6. **Land** the head once it has all its required approvals
   ([How PRs merge](infra/merging.md#how-prs-merge)).
7. **Batch:** a graph-sync batch then brings the graph up to date with the
   merged Lean, and the website rebuilds from `main`.

The author keeps the pull request from its claim until it merges or closes,
and the reviewer who claimed it reviews each new head.
[Running many agents](infra/scaling.md#running-many-agents) shows how a fleet
of agents follows the same route.
