# Auctions and mechanism design: a graduate semester

Two bidders with values drawn independently and uniformly from $[0,1]$ face a seller. Vickrey's second-price auction earns $1/3$ in expectation; adding a reserve price of $1/2$ raises this to $5/12$; inviting a third bidder instead earns $1/2$. Yet at the profile $(0.8, 0.1)$ with a third bid of $0.2$, the reserve auction collects $0.5$ and the three-bidder Vickrey auction only $0.2$. This course builds the mathematics that explains both facts: which rules make truthful reporting optimal, what those rules can earn, and which comparisons hold in expectation but not profile by profile.

The course has fifteen weekly lessons; the fifteenth is the capstone. Each lesson states its objectives, the earlier lessons and library declarations it builds on, the model with every assumption it needs, and the proof ideas developed step by step. Exercises, progressively harder, and their worked solutions are in [Problem sets](problem-sets.md).

## Who this course is for

**Prerequisites.** Measure-theoretic probability (product measures, Fubini's theorem, independence, distribution functions), real analysis (monotone functions, Lebesgue and Riemann integrals, integration by parts), linear programming duality, and a first course in game theory (Nash equilibrium, Bayesian games). The undergraduate route through the [Game Theory roadmap](../../../blueprint/roadmap/GameTheory/README.md) covers the last item.

**Diagnostic.** Before Lesson 1, (i) show that a nondecreasing function on $[a,b]$ is Riemann integrable and that $\int_s^t Q \in [(t-s)Q(s), (t-s)Q(t)]$ for $s\le t$; (ii) compute the expected second-highest of three independent uniform values on $[0,1]$; (iii) write the dual of $\max\{c^\top x : Ax\le b,\ x\ge0\}$. If (ii) takes more than a few lines, review order statistics first.

## How the book is organized

| Chapter | Lessons | Theme |
| --- | --- | --- |
| [Foundations](foundations.md) | 1–5 | Rules as games, timing of information, revelation, Groves payments, Vickrey and reserves |
| [Single-parameter mechanisms](single-parameter.md) | 6–8 | Myerson's characterization, interim assignment and revenue equivalence, order statistics and bid shading |
| [Revenue](revenue.md) | 9–11, 13 | Regular optimal auctions, ironing, competition versus optimization, simple versus optimal mechanisms |
| [Multidimensional mechanisms](multidimensional.md) | 12, 14 | Cyclic monotonicity and payments, revenue with two goods, menu size |
| [Frontier](frontier.md) | 14 (research part) | A dated open problem and a proved partial result |
| [Problem sets](problem-sets.md) | 1–15 | Basic, synthesis and boundary exercises with worked solutions; the capstone |

Lesson 12 does not depend on Lessons 6–11 and may be read before the revenue chapter.

## Standing conventions

These assumptions hold throughout unless a lesson varies one explicitly.

1. **Private values.** An agent's utility depends on its own type and the outcome only. Lesson 2 records where Atlas statements allow utilities that depend on the whole type profile.
2. **Quasilinear utility.** Payments go *to* the seller; utility is value minus payment. An agent who does not participate gets utility zero.
3. **Single-item feasibility.** Allocation probabilities are nonnegative and sum to at most one at **every** profile, so withholding the item is feasible. Bounds on each coordinate separately are not a substitute (Lesson 9 shows the difference).
4. **Incentive compatibility is relative to legal reports.** A truthful report must beat every legal report, not only reports that occur on the equilibrium path and not only almost every report.
5. **Continuous types.** Joint payoffs must be measurable and integrable, and so must each slice obtained by fixing one agent's legal report.
6. **Ties.** Where virtual scores are equal, the tie is broken by a rule that does not depend on the raw own report. No sale is always allowed, and zero scores are handled explicitly. Equal virtual scores are not the same thing as equal raw bids.
7. **Revenue questions** assume truthful implementation (or the stated Bayes–Nash equilibrium), a risk-neutral seller, and the participation constraint the lesson names.
8. **Different numbers of bidders** live on different probability spaces: the expectation for $n$ bidders and the expectation for $n+1$ bidders are integrals against different product measures.
9. **Optimal revenue.** For one item and a given product law of values, *optimal revenue* is the supremum of expected revenue over the **benchmark class**: mechanisms whose allocation and payment rules are measurable, that are single-item feasible (convention 3), Bayesian incentive compatible over legal reports (convention 4) and interim individually rational, with payments integrable jointly and on every legal own-report slice (convention 5), all under that same law. Capacity alone does not bound payments; participation and integrability do. Unless a lesson says otherwise, *optimal* and *every mechanism* refer to this class.
10. **Numbering.** Agents are numbered from $1$ in the text, except in Exercises 2.2 and 4.3(c), which follow the Lean files and number them from $0$; the Lean files always number agents from $0$.

## Reading the formal anchors

Every lesson ends with **Formal anchors**: the Atlas statement pages it relies on and any Lean declarations not already linked in its text, from the repository at revision [`c0bc7ba`](https://github.com/facebookresearch/atlas-lean/tree/c0bc7bac03a9c919dfb96f0fa473ed872171b95e) (December 4, 2026). Declaration names are relative to the namespace `MathlibExt.GameTheory.MechanismDesign` unless they begin with `ProbabilityTheory` or are global (`vickreyPrice`, `vickreyWinner`, `vickreyUtility`, `myersonPayment`, `myerson_payment_dsic`, `myerson_payment_zero`).

- A declaration name links to its roadmap page when one is linked to it, and otherwise to its line in the Lean source.
- A **statement page** is a roadmap page that states a result; the site shows whether a Lean declaration is linked to it. A statement page is not a proof.
- A result described in a lesson **without** a name or a link is part of the course's mathematics and is proved in the lesson or in its worked solutions. Treat those proofs as the material to master; do not cite them as library results.

Read each declaration's hypotheses before using it. Several differ from the textbook statement in ways that matter: for example, the revenue identity of Lesson 9 assumes allocation probabilities in $[0,1]$ coordinate by coordinate, which is weaker than single-item feasibility, and Vickrey's theorem in the VCG form assumes at least two agents.

## Checking the Lean exercises

Each worked solution ends with **Checked in Lean**, which links the exact checks of that exercise: a line of a Lean file in this directory, a library test, a library file at a later revision of `main` (for results merged after the revision these pages pin; marked with that revision), or a file in a pull request (pinned to a commit and marked as not merged at the snapshot). Merge status throughout these pages is as of the **snapshot**, `main` at revision [`9486302`](https://github.com/facebookresearch/atlas-lean/tree/9486302ee45e67cc6e2063f31b732a2df324b18e) (December 4, 2026); pull requests may have merged since. These files are not modules of the library, and the repository's continuous integration does not build them.

**Status.** At revision [`6d079ec`](https://github.com/facebookresearch/atlas-lean/tree/6d079ec57c3f95cae7a3575f3d748c3df00053a0) (December 4, 2026) of `main`, seven of these files compile with `main` alone. Each of the others still needs library modules from pull requests that were not merged at that revision, listed below; it compiles on a checkout that also contains those pull requests:

| Lean file | With `main` at `6d079ec` | Still needed from pull requests not merged at that revision |
| --- | --- | --- |
| [Capstone.lean](Capstone.lean) | needs modules not on `main` | `MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalAuction` (#19196) |
| [CapstoneDerivations.lean](CapstoneDerivations.lean) | compiles | none |
| [CommonReserve.lean](CommonReserve.lean) | needs modules not on `main` | `MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve` (#19176) |
| [ContinuousRochetExercise.lean](ContinuousRochetExercise.lean) | needs modules not on `main` | `MathlibExt.GameTheory.MechanismDesign.RochetLottery` (#19291) |
| [FiniteExpectations.lean](FiniteExpectations.lean) | needs modules not on `main` | `MathlibExt.GameTheory.MechanismDesign.RochetLottery` (#19291) |
| [FormatExercises.lean](FormatExercises.lean) | compiles | none |
| [Foundations.lean](Foundations.lean) | compiles | none |
| [Heterogeneous.lean](Heterogeneous.lean) | needs modules not on `main` | `MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction` (#19310), `MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue` (#19192) |
| [Participation.lean](Participation.lean) | compiles | none |
| [PublicDecision.lean](PublicDecision.lean) | compiles | none |
| [ReserveVirtual.lean](ReserveVirtual.lean) | needs modules not on `main` | `MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalAuction` (#19196) |
| [ThirdBidderVirtual.lean](ThirdBidderVirtual.lean) | needs modules not on `main` | `MathlibExt.GameTheory.MechanismDesign.BulowKlemperer` (#19323) |
| [Thresholds.lean](Thresholds.lean) | compiles | none |
| [WelfareAndRevenue.lean](WelfareAndRevenue.lean) | compiles | none |
| [WorkedDetails.lean](WorkedDetails.lean) | needs modules not on `main` | `MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalAuction` (#19196) |

Each recipe checks the course files (the sources in this directory) with `lake env lean` and first builds, with `lake build`, only the library modules they import; the library code comes from the checkout the recipe runs in. Both recipes run in a child `bash` (version 3.2 or later, so the stock macOS shell works), so a failure stops the recipe without closing your shell, and both stop if a course file or the list of imported modules is missing. The worktree recipe fetches Mathlib's prebuilt build with `lake exe cache get` before building; for the full recipe, run the same setup in your checkout if you have not already.

**The seven files on `main` alone.** The course files are not on `main`. From a checkout of this course, the following fetches the revision above if it is missing (shallow clones included), makes a disposable worktree of `main` at that revision, copies in only this directory from your checkout's current commit, fetches Mathlib's prebuilt build with `lake exe cache get`, and checks the seven files there; `main`'s library, toolchain and manifest are left untouched. The worktree is removed when the recipe ends, whether or not the check succeeds, so a build cache fetched for it is not kept:

```sh
bash <<'EOF'
set -euo pipefail
repo="$(git rev-parse --show-toplevel)"
course="$(git -C "$repo" rev-parse HEAD)"
main=6d079ec57c3f95cae7a3575f3d748c3df00053a0
d=docs/teaching/auctions-and-mechanism-design
git -C "$repo" cat-file -e "$course:$d" 2>/dev/null || { echo "this checkout has no $d" >&2; exit 1; }
if ! git -C "$repo" cat-file -e "$main^{commit}" 2>/dev/null; then
  if [ "$(git -C "$repo" rev-parse --is-shallow-repository)" = true ]; then git -C "$repo" fetch --depth=1 origin "$main" || true; else git -C "$repo" fetch origin "$main" || true; fi
fi
git -C "$repo" cat-file -e "$main^{commit}" 2>/dev/null || { echo "revision $main is not available; fetch it from the repository first" >&2; exit 1; }
parent="$(mktemp -d)"
work="$parent/main"
cleanup() {
  cd "$repo"
  if [ -d "$work" ]; then git -C "$repo" worktree remove --force "$work" || echo "could not remove the worktree $work" >&2; fi
  rmdir "$parent" 2>/dev/null || echo "left the directory $parent" >&2
}
trap cleanup EXIT
git -C "$repo" worktree add --detach "$work" "$main"
git -C "$repo" archive "$course" "$d" | tar -x -C "$work"
cd "$work"
lake exe cache get
files=("$d/CapstoneDerivations.lean" "$d/FormatExercises.lean" "$d/Foundations.lean" "$d/Participation.lean" "$d/PublicDecision.lean" "$d/Thresholds.lean" "$d/WelfareAndRevenue.lean")
for f in "${files[@]}"; do test -f "$f" || { echo "missing course file: $f" >&2; exit 1; }; done
mods=()
while IFS= read -r m; do mods+=("$m"); done < <(grep -hoE '^(public )?import MathlibExt[.A-Za-z0-9_]*' "${files[@]}" | awk '{print $NF}' | sort -u)
test "${#mods[@]}" -gt 0 || { echo "no imported library modules found" >&2; exit 1; }
lake build "${mods[@]}"
for f in "${files[@]}"; do lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$f"; done
echo "checked ${#files[@]} files"
EOF
```

**All the files.** In a checkout that contains this course and the pull requests listed in the table, run from the repository root:

```sh
bash <<'EOF'
set -euo pipefail
d=docs/teaching/auctions-and-mechanism-design
shopt -s nullglob
files=("$d"/*.lean)
test "${#files[@]}" -eq 15 || { echo "expected 15 course files in $d, found ${#files[@]}" >&2; exit 1; }
for f in "${files[@]}"; do test -f "$f" || { echo "missing course file: $f" >&2; exit 1; }; done
mods=()
while IFS= read -r m; do mods+=("$m"); done < <(grep -hoE '^(public )?import MathlibExt[.A-Za-z0-9_]*' "${files[@]}" | awk '{print $NF}' | sort -u)
test "${#mods[@]}" -gt 0 || { echo "no imported library modules found" >&2; exit 1; }
lake build "${mods[@]}"
for f in "${files[@]}"; do lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$f"; done
echo "checked ${#files[@]} files"
EOF
```

## Schedule

| Week | Lesson | Hand in |
| --- | --- | --- |
| 1 | [1. From a rule to a game](foundations.md#lesson-1-from-a-rule-to-a-game) | Payoffs from a transfer vector; the strategy-induced direct rule |
| 2 | [2. Timing of information and participation](foundations.md#lesson-2-timing-of-information-and-participation) | A two-state conditional utility; an ex-post loss that averages to a gain |
| 3 | [3. Revelation](foundations.md#lesson-3-revelation) | Simulate a non-identity encoding and compare both payment coordinates |
| 4 | [4. Efficient allocation and Groves payments](foundations.md#lesson-4-efficient-allocation-and-groves-payments) | Exhaust every unilateral report in a finite instance, with and without a fee |
| 5 | [5. One item, Vickrey and reserves](foundations.md#lesson-5-one-item-vickrey-and-reserves) | Tied highs, equal reserve, one bidder; a profitable withholding |
| 6 | [6. Single-parameter characterization](single-parameter.md#lesson-6-single-parameter-characterization) | Integrate a step allocation and recover the critical bid |
| 7 | [7. Interim assignment and revenue equivalence](single-parameter.md#lesson-7-interim-assignment-and-revenue-equivalence) | Interim payments for $Q(t)=t$; different receipts with equal interim rules |
| 8 | [8. Order statistics and bid shading](single-parameter.md#lesson-8-order-statistics-and-bid-shading) | Best responses over the entire legal bid space for two formats |
| 9 | [9. Regular optimal auctions](revenue.md#lesson-9-regular-optimal-auctions) | Virtual values for heterogeneous bidders; the capacity boundary |
| 10 | [10. Irregularity and ironing](revenue.md#lesson-10-irregularity-and-ironing) | Knots, slopes and pooling for a three-point prior |
| 11 | [11. Competition versus optimization](revenue.md#lesson-11-competition-versus-optimization) | The fallback auction and its revenue before optimality |
| 12 | [12. Cyclic monotonicity and payments](multidimensional.md#lesson-12-cyclic-monotonicity-and-payments) | Prices from anchored path lengths, without assuming a shortest path |
| 13 | [13. Simple mechanisms versus the optimum](revenue.md#lesson-13-simple-mechanisms-versus-the-optimum) | Trace fixed-order offers; welfare versus revenue guarantees |
| 14 | [14. Revenue with two goods](multidimensional.md#lesson-14-revenue-with-two-goods) and [the frontier](frontier.md) | The nine types of a lottery example; a dated open problem |
| 15 | [15. Capstone](problem-sets.md#lesson-15-capstone-two-derivations-of-every-number) | Two independent derivations of each expectation, then falsify a stronger claim |

## Assessment

Weekly problem sets (40%): each has a basic computation, a synthesis proof and a boundary case. A solution earns full credit only if it states which standing convention or hypothesis it uses and where. Two in-class derivations (20%): Myerson's envelope formula without differentiability, and the potential construction of Lesson 12. Capstone (40%): every number in the opening paragraph, each derived twice by independent methods, plus one claim that the numbers refute.

## Main sources

- N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007: Chapter 9 (N. Nisan, "Introduction to mechanism design (for computer scientists)").
- R. B. Myerson, "Incentive compatibility and the bargaining problem", *Econometrica* 47(1) (1979); "Optimal auction design", *Mathematics of Operations Research* 6(1) (1981), 58–73, first circulated as Discussion Paper 362, Center for Mathematical Studies in Economics and Management Science, Northwestern University (1978).
- T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, [Lecture 2](https://theory.stanford.edu/~tim/f13/l/l2.pdf), [Lecture 3](https://theory.stanford.edu/~tim/f13/l/l3.pdf), [Lecture 5](https://theory.stanford.edu/~tim/f13/l/l5.pdf), [Lecture 6](https://theory.stanford.edu/~tim/f13/l/l6.pdf).
- V. Krishna, *Auction Theory*, 2nd ed., Academic Press, 2010, Chapter 2; V. Krishna and J. Morgan, "An analysis of the war of attrition and the all-pay auction", *Journal of Economic Theory* 72(2) (1997), 343–362.
- J. Bulow and P. Klemperer, "Auctions versus negotiations", *American Economic Review* (1996).
- J. D. Hartline, *Mechanism Design and Approximation*, book manuscript, Chapter 3.
- S. Chawla, J. D. Hartline, D. L. Malec and B. Sivan, "Multi-parameter mechanism design and sequential posted pricing", *STOC* 2010, 311–320.
- J.-C. Rochet, "A necessary and sufficient condition for rationalizability in a quasi-linear context", *Journal of Mathematical Economics* 16(2) (1987), 191–200; I. Ashlagi, M. Braverman, A. Hassidim and D. Monderer, "Monotonicity and implementability", *Econometrica* 78(5) (2010), 1749–1772.
- S. Hart and P. J. Reny, "Maximal revenue with multiple goods: nonmonotonicity and other observations", *Theoretical Economics* 10(3) (2015), 893–922; S. Hart and N. Nisan, "Selling multiple correlated goods: revenue maximization and menu-size complexity", *Journal of Economic Theory* 183 (2019), 991–1029; M. Babaioff, Y. A. Gonczarowski and N. Nisan, "The menu-size complexity of revenue approximation", *Games and Economic Behavior* 134 (2022), 281–307, preprint [arXiv:1604.06580v4](https://arxiv.org/abs/1604.06580v4).

Next: [Foundations](foundations.md).
