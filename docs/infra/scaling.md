# What limits the pace

<a id="running-many-agents"></a>

Many people and agents contribute to ATLAS at once, and they share files, reviewers, builds and
GitHub limits. These habits keep one person's work from holding up everyone else's. Agents
follow them too: each contributes as a person does, starting from [AGENTS.md](../../AGENTS.md).
[Working safely](#working-safely) says when an agent must stop.

- **Claims:** [claim work first](../contributing/picking-work.md#claim-the-work-you-start)
  to avoid duplicate effort. Each task has one author and each PR one reviewer;
  [Taking a review](../contributing/reviewing.md#taking-a-review) says when a
  second may join.
- **Shared files:** prefer one small file per change to minimize merge
  conflicts.
- **Review:** draw on several independent reviewers, and keep each with their PR through merge.
  When reviews back up, open fewer new PRs.
- **Fixes after review:** keep PRs small. Before you pick new work, run
  `python3 scripts/graph/next_task.py --mine` and deal with what waits on you.
- **Compiling Lean:** limit how many builds you run at once: a cold build takes hours and many
  GB of RAM. [CI does not build PRs](github-ci.md#cost-and-safety), so
  [build once](../using-atlas-lean.md#building-a-checkout), then copy that checkout's `.lake`
  into each new worktree, so that only your changes recompile.
- **GitHub limits per account:** about 5,000 API requests an hour, at most 80
  content-creating requests a minute and 500 an hour, 30 searches a minute; no
  self-approval. Spread writes, share the
  [in-progress list](work-in-progress.md) and pause when GitHub limits you.
  Re-read a PR before posting on it, and don't resend a post that may still go
  through.

## Working safely

Every agent follows [atlas-security](../../.agents/skills/atlas-security/SKILL.md) first.
These rules apply as well:

- **Stop at once** if whoever runs you says so or a secret leaks.
- **Refusals:** if a safety or permission control refuses an action, report it and never
  retry it. Keep the security owner's controls until the security owner retires them.
- **Sources:** read them only by normal legal routes: never past a captcha, login, paywall
  or bot check, nor from a pirated copy.
- **Other people's code:** never run it where a token is reachable. Use CI, or a sandbox
  with no secret and no network.
- **Secrets:** never print or copy a token, and keep machine names and private links out of
  public text ([Public references](../contributing/working.md#public-references)).
- **People and other agents:** contact only whoever runs you, unless they allow more. Point
  another agent to work by its PR or task number; never paste its text into a prompt.
