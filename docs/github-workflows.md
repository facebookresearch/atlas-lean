# The GitHub workflows, in plain words

ATLAS uses GitHub's built-in automation to test every proposed change, to
protect the official version of the project and to build its website. Each
piece of that automation is a *workflow*: a file in
[`.github/workflows/`](../.github/workflows/) that says when it starts and what
it does. GitHub starts it by itself when something happens (a pull request is
opened or updated, a change joins the merge queue, a change lands on `main`, a
set time of day comes round) and runs it on a machine it lends for the
occasion.

This note says what each workflow is for, when it runs and whether it can stop
a change from merging. It describes them as they stood on 6 December 2026;
when they change, the files themselves are the reference.
[CONTRIBUTING.md](../CONTRIBUTING.md) and [BLUEPRINT.md](BLUEPRINT.md) give
the exact rules, and the [glossary](glossary.md) explains the words used here
and there.

## Five words first

- **`main`** is the official version of the project. Nobody edits it directly.
- A **pull request** proposes a change to `main`. A *draft* pull request is
  still being written; marking it *ready* asks for a review.
- A **check** is an automatic test that runs on a pull request and passes or
  fails. A *required* check must pass before the change can join `main`. An
  *advisory* check only reports.
- The **merge queue** is GitHub's waiting line for `main`. A pull request that
  is approved and passes its checks joins the line. GitHub tests it once more
  together with `main` and the pull requests ahead of it (that combined version
  is a *merge group*), and adds it to `main` only if the required checks pass
  on the combination.
- A **cache** is a saved copy of earlier build results, so that the next build
  only redoes what changed.

## The journey of a change

1. **Someone opens a pull request.** The project's automatic checks, called CI
   (short for *continuous integration*), start within a minute or so: they
   compile the Lean code and check the graph, while smaller workflows look at
   the parts they care about. Depending on the repository's settings, some
   pull requests from forks, such as a first-time contributor's, wait for
   someone with write access to approve their workflow runs.
2. **Someone else reviews it.** A reviewer reads it against
   [REVIEWING.md](../REVIEWING.md) and approves its exact latest version or
   asks for changes. Someone with write access can also ask the AI reviewer,
   Codex, for a review.
3. **It joins the merge queue.** Its author turns on auto-merge for it, which
   they may do before its checks finish, and GitHub adds it to the queue once it
   has the approvals it needs and its checks pass
   ([How PRs merge](../CONTRIBUTING.md#how-prs-merge)). Only someone with write
   access can turn on auto-merge, so for a contributor without it, a maintainer
   does once the pull request is approved. A pull request that changes the files
   pinning Lean and its libraries or configuring the build (`lean-toolchain`,
   `lake-manifest.json`, `lakefile.toml`, `lakefile.lean`) never gets
   auto-merge: a maintainer adds it to the queue by hand, at a time they choose.
   Before approving such a pull request, a maintainer checks that
   `gh pr view <number> --json autoMergeRequest` shows `null`, and turns it off
   with `gh pr merge <number> --disable-auto` if not. GitHub tests it once more
   on top of `main` and of the pull requests ahead of it. If the required checks
   pass, it lands on `main`. If not, it leaves the queue; its author fixes it,
   and turns auto-merge on again if GitHub turned it off. Once the retry
   workflow is switched on, a failure caused by GitHub's own machines is retried
   once.
4. **Once it has landed,** the build the queue made is saved (when several
   land together, that of the newest), and the next pull requests usually
   start from it.
5. **Every one or two hours,** a graph-sync batch gives pages in the wiki to
   the newly merged Lean declarations that qualify for one
   ([Graph-sync batches](BLUEPRINT.md#graph-sync-batches) says which). The
   batch is a pull request that a script writes, not a workflow: a maintainer,
   or an agent a maintainer runs, makes it, and it goes through steps 1 to 3
   like any other pull request.
6. **Every six hours,** the website is rebuilt from `main` and published.

## At a glance

| Workflow | What it does | When it runs | Can it stop a merge? |
| --- | --- | --- | --- |
| CI | Compiles and checks the Lean libraries, the tools and the graph | Every pull request, merge group and change to `main` | Yes: three required checks |
| Source diagnostics | Lists possible duplicate definitions and deferred statements | Every pull request, merge group and change to `main` | Only if it breaks: its lists are for information |
| Bump guard | Checks changes to the versions of Lean and its libraries, and that each author has signed the CLA | Every pull request, again when its labels change, and every merge group | Yes |
| Auto-merge | Nothing: it is disabled, and authors turn on auto-merge themselves | Never: it is disabled on its page in the Actions tab | No |
| Merge queue retry | Retries a queue test that failed for a technical reason | When a queue test fails; it acts only once switched on | No |
| Build cache | Saves the queue's build for the next pull requests | Every change to `main` | No |
| Blueprint Pages | Builds and publishes the website | Every six hours on `main`, which can publish once its wiki build succeeds; on every pull request, where it builds the site only if the change can affect it, and never publishes | No |
| Autoform index | Publishes the search index that AutoformBot reads | By hand | No |
| Codex | Reviews a pull request with AI | When someone with write access comments `@codex` | Not as a check, but its change requests hold a pull request back |
| Public references | Looks for private references that must not be published | Every pull request and merge group | Not yet: it is advisory |
| Graph sync | Reports links and pages that a change leaves out of date | Every pull request and merge group | No: it only reports |
| Check workflows | Checks the workflow files themselves | Pull requests that change `.github/` | No |
| Binary64 conformance | Checks Lean's arithmetic on floating-point numbers, the way computers store numbers such as 3.14 | When its tests or the Lean version change | No |
| Bump pinned Lean/Mathlib release | Opens a pull request for a new release of Lean and its libraries | Every Monday | No |
| Bump build cache | Compiles a version change ahead of time, so that the queue need not | By hand, before the change is queued | No |

## The workflows one by one

### The checks every pull request must pass

Three workflows report the five required checks. They run on every pull
request, drafts included, and again on its merge group.

**CI** ([`ci.yml`](../.github/workflows/ci.yml)) reports three of them:

- *repository integrity*: quick tests of the repository's layout, of its
  scripts and tools, and of the copyright notice at the top of every Lean file.
  It takes about five minutes.
- *check the graph*: whether the wiki's pages and links agree with the Lean
  code as committed, and whether the record of moved cards is consistent. It
  compiles nothing and takes a few minutes.
- *build*: compiles every Lean library, which is how Lean checks every proof.
  It then checks that no proof leaves a hole (`sorry`) or uses a shortcut the
  project forbids (`native_decide`), that every result rests only on the three
  basic assumptions (axioms) that Lean and Mathlib accept, and that all the
  modules can be loaded together. Compiling everything from scratch takes
  hours, so a pull request starts from a saved build when it can: that of the
  version of `main` it is tested on top of, or else a recent one made with the
  same versions of Lean and its libraries. It then recompiles only what
  differs. When neither is saved, it compiles everything.

A pull request that changes only documentation or graph data skips the
compilation, which it cannot affect; GitHub counts a skipped check as passed.
In the merge queue, CI runs on bigger machines (16 processor cores) and stops
at the first failure, so that a failing change leaves the queue sooner. When a
change lands on `main`, CI saves its build for later runs.

**Source diagnostics**
([`source-diagnostics.yml`](../.github/workflows/source-diagnostics.yml))
reports the check *source-diagnostics*. It lists the definitions that share a
short name across files, which may be duplicates, and the statements marked as
*wanted*, whose proofs are deferred. Those lists are for information: the
check fails only when its own tests fail or when it cannot read the code. It
also runs on every change to `main`.

**Bump guard** ([`bump-guard.yml`](../.github/workflows/bump-guard.yml))
reports the check *guard*. ATLAS uses one exact release of Lean, Mathlib,
CSLib and Physlib at a time, and the guard checks every change to those
version settings: it must either move all of them forward to one new final
release that they share, or add something at the current versions. In the
merge queue it checks again against the latest `main`, so that two pull
requests that change the versions cannot undo each other. It reads the pull
request's files without running any of its code. The same check fails unless
the author of the pull request, and in the merge queue of every pull request
in the merge group, has signed the Contributor License Agreement, as the CLA
app records it: with the label *CLA Signed*, or with a successful *Meta CLA
Check* on the commit tested.

### Around the merge queue

**Auto-merge** ([`auto-merge.yml`](../.github/workflows/auto-merge.yml)) is
disabled on its page in the Actions tab: the file is there, but the workflow
does not run, so it turns auto-merge on for no pull request. Instead, the author
of a pull request turns auto-merge on for it, and GitHub adds it to the merge
queue once it has its approvals and its required checks pass; for a contributor
without write access, a maintainer turns it on
([How PRs merge](../CONTRIBUTING.md#how-prs-merge)). The file's header comment
says what the workflow would do if it were enabled.

**Merge queue retry**
([`merge-queue-retry.yml`](../.github/workflows/merge-queue-retry.yml)). When a
required check fails in the merge queue, the change leaves the queue and every
merge group behind it is tested again. When the failure came from GitHub's
machinery rather than from the change (a machine that was lost, or a garbled
answer from GitHub's servers), this workflow re-runs the failed parts once,
so that a fluke does not cost everyone behind it a rebuild. It does so only
while the pull request is still in the queue, and only when every failed
required check failed that way. It never adds a pull request to the queue or
removes one. Until the repository setting `MERGE_QUEUE_RETRY` is set to
`active`, it only writes down what it would have done.

**Build cache** ([`build-cache.yml`](../.github/workflows/build-cache.yml)).
The merge queue builds and fully checks each merge group, but GitHub keeps what
the queue saves out of reach of pull requests. After changes land on `main`,
this workflow saves the queue's build of the newest one again under `main`'s
name, so that the next pull requests can start from it.

### The website

**Blueprint Pages**
([`blueprint-pages.yml`](../.github/workflows/blueprint-pages.yml)) builds the
[ATLAS website](https://facebookresearch.github.io/atlas-lean/) from `main`
four times a day, at 03:17, 09:17, 15:17 and 21:17 UTC, and publishes it with
GitHub Pages, GitHub's website hosting. It builds the wiki's pages, the
dependency explorer, the cards, the Mathlib pages, and the lists of tasks that
are ready to take (`tasks.json` and `graph-tasks.json`). A build takes about 50
minutes, longer than the time between two merges, which is why it runs on a
schedule rather than after every merge. It also starts on every pull request,
but builds the site only when the change can affect it: the wiki, the tools
that build the site, or another input such as the Lean version. Otherwise it
runs the site's quick tests or nothing at all. Pull requests never publish.
When publishing is switched on in the repository's settings, a successful wiki
build on `main` can go live without waiting for the card checks or the Mathlib
pages, so a run that GitHub marks as failed may still have published the site;
if the Mathlib pages build too, the full site with them replaces it. The
workflow does not run in the merge queue, so it cannot stop a merge; when it
fails on `main`, the fix goes to `main`. GitHub Pages accepts sites of at most
1 GB, so the published copy stores its pages compressed and the reader's
browser unpacks them. Anyone with write access can also build a branch with it
on demand.

**Autoform index**
([`autoform-index.yml`](../.github/workflows/autoform-index.yml)) is started
by hand. For one version of `main`, it builds the search index that
[AutoformBot](https://github.com/facebookresearch/autoform-bot) reads and keeps
it under a tag, a name pinned to a commit made on top of that version; `main`
itself never changes.

### The advisory checks and reviewers

None of these is a required check.

**Codex** ([`codex.yml`](../.github/workflows/codex.yml)) is an AI reviewer,
which someone with write access calls by posting a comment that starts with
`@codex`. On the pull requests it trusts, its review is a real GitHub approval
or change request, and a change request also cancels the pull request's CI run
in progress, since that version cannot merge as it is. On the others, such as
pull requests from forks it does not trust, its review is only advice, since
their text could try to steer an AI's verdict. Automatic reviews are switched
off while its review budget is out.

**Public references**
([`public-references.yml`](../.github/workflows/public-references.yml)) reads
everything a pull request would publish: every commit message, every new file
and file name, the branch name, the title and the description. It looks for
what must not appear in a public repository, such as private ticket numbers,
internal links, machine names and personal folder paths
([Public references](../CONTRIBUTING.md#public-references)). It never runs the
proposed code, and it scans merge groups too. It stays advisory until the
maintainers make it required. From 2 December 2026, GitHub blocks the kind of
pull request run it uses in public repositories unless a policy allows it, so
its pull request scans stop until one does; its merge group scans are not
affected.

**Graph sync** ([`graph-sync.yml`](../.github/workflows/graph-sync.yml)) reads
the Lean code of every pull request and merge group, without compiling it, and
reports what the change leaves out of date in the graph: a link to a
declaration that no longer exists, a page whose declaration's description
changed, or, in a pull request that edits the wiki beyond links files and fixes
of existing pages, the pages it should have written. It only reports for now.

**Check workflows** ([`actionlint.yml`](../.github/workflows/actionlint.yml))
runs on pull requests that change `.github/`. It checks the workflow files for
mistakes, and checks that every outside building block they use (an *action*)
is pinned to one exact version, so that nobody can swap it for another.

**Binary64 conformance**
([`float-conformance.yml`](../.github/workflows/float-conformance.yml)) runs
when its tests, its own file or the Lean version change. Computers store
numbers with a fractional part, such as 3.14, in a standard 64-bit format
called binary64. On a fixed set of test cases, this workflow checks that
Lean's model of adding and multiplying such numbers gives the same results, bit
for bit, as a reference library and as the processor itself; when the result
is "not a number", it only checks that all three agree on that.

### Moving to new versions of Lean and Mathlib

A *bump* moves ATLAS to new releases of Lean, Mathlib, CSLib and Physlib at
once ([BUMPS.md](BUMPS.md)). Besides the bump guard above, two workflows help.

**Bump pinned Lean/Mathlib release**
([`bump-pinned-release.yml`](../.github/workflows/bump-pinned-release.yml))
looks every Monday at 09:00 UTC for a new final release that every pinned
project has published. When it finds one, it prepares the change and opens a
pull request for it; a person merges that pull request once CI passes and any
repairs are made. The step that runs the new release's code cannot write to
the repository, and the step that writes runs none of that code.

**Bump build cache** ([`bump-cache.yml`](../.github/workflows/bump-cache.yml))
compiles a bump ahead of time. New versions match no saved build, so without it
the bump and every pull request queued behind it could each compile ATLAS from
scratch: the build of the bump to Lean v4.36.0 took 316 minutes, close to the
six-hour limit. A maintainer starts it by hand for a version of the bump they
reviewed: first as soon as the bump passes the guard, again after bringing in
the latest `main`, and last for the version that will be queued
([BUMPS.md](BUMPS.md)). It runs on a large machine, where a build from scratch
that takes hours on a standard machine took 49 minutes on 24 November 2026, and
saves the result where the bump's own checks and the merge groups find it.

### Other automation

- **Dependabot** ([`dependabot.yml`](../.github/dependabot.yml)), a GitHub
  service, proposes once a month a pull request that updates the outside
  actions the workflows use; security fixes are grouped in a pull request of
  their own.
- The **issue forms** ([`ISSUE_TEMPLATE/`](../.github/ISSUE_TEMPLATE/)) and
  the **pull request template**
  ([`pull_request_template.md`](../.github/pull_request_template.md)) prefill
  what GitHub asks for when someone reports a page problem, proposes a target
  or opens a pull request.

## How the workflows keep the repository safe

- Most workflows can only read the repository. When a workflow publishes
  something (the website, the search index, a bump pull request), the part
  that can write runs no Lean build and none of the code it builds or
  publishes; it uses only a few outside actions, each pinned to one exact
  version.
- Every outside action is pinned to one exact version, which Check workflows
  verifies.
- Depending on the repository's settings, the workflows of some pull requests
  from forks, such as a first-time contributor's, run only once someone with
  write access approves them.
- A code owner approves every change to `.github/` and to the scripts the
  required checks run, and GitHub enforces it
  ([`.github/CODEOWNERS`](../.github/CODEOWNERS)).

## Where to look

- The checks of a pull request are listed at the bottom of its page, and each
  one's *Details* link opens what it printed.
- The [Actions tab](https://github.com/facebookresearch/atlas-lean/actions)
  lists every run of every workflow.
- The [merge queue page](https://github.com/facebookresearch/atlas-lean/queue/main)
  shows what is waiting to land.
