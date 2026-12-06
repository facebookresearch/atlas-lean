# Algorithmic mechanism design

**Graduate algorithms and economics, fourteen weeks.** How much welfare or revenue can a feasible algorithm guarantee when its inputs come from people who can lie? A fast allocation rule, a truthful mechanism and a good approximation are three distinct claims. For each mechanism, hand in the input, the allowed deviations, the comparator, the inequality and the proof. A number without those five things is not an approximation guarantee.

**Entry.** Finite sets, induction on lists, greedy algorithms, dynamic programming, inequalities for finite sums and elementary probability. Bayesian pricing in week 12 also needs independence, expectation and one-variable integration. The [combinatorial auctions](../../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/README.md) pages give background on bundles; valuation classes, Walrasian equilibrium and bundle-specific VCG belong there, and offline search for a mechanism belongs to automated mechanism design. This course implements specific rules.

## Semester

| Week | Unit | Builds on | Checked solutions |
|---|---|---|---|
| 1 | [Represent one bidder](01-represent-a-market.md) | none | [`Markets.lean`](lean/Markets.lean) |
| 2 | [Allocation, welfare and payment](02-feasibility-and-benchmarks.md) | 1 | [`Welfare.lean`](lean/Welfare.lean), [`Markets.lean`](lean/Markets.lean) |
| 3 | [Query a bidder](03-access-models.md) | 1–2 | [`Markets.lean`](lean/Markets.lean) |
| 4 | [Critical bids for binary service](04-binary-service.md) | 2 | [`Incentives.lean`](lean/Incentives.lean) |
| 5 | [A private bundle and a private value](05-private-bundle-and-value.md) | 1, 4 | [`Incentives.lean`](lean/Incentives.lean) |
| 6 | [Execute the greedy allocation](06-greedy-allocation.md) | 1, 2, 5 | [`Greedy.lean`](lean/Greedy.lean) |
| 7 | [Charge the comparator](07-approximation-and-tightness.md) | 6 | [`Greedy.lean`](lean/Greedy.lean) |
| 8 | [Price the greedy rule (capstone I)](08-critical-prices.md) | 5–7 | [`Capstone.lean`](lean/Capstone.lean), Part I |
| 9 | [Exact knapsack](09-exact-knapsack.md) | 2, 4 | [`Knapsack.lean`](lean/Knapsack.lean) |
| 10 | [Approximate knapsack](10-approximate-knapsack.md) | 4, 9 | [`Knapsack.lean`](lean/Knapsack.lean) |
| 11 | [Maximal in range and in distributional range](11-maximal-in-range.md) | 2, 4 | [`Ranges.lean`](lean/Ranges.lean), [`Capstone.lean`](lean/Capstone.lean) Part II |
| 12 | [Set and offer prices](12-pricing.md) | 2, 4, 11 | [`Pricing.lean`](lean/Pricing.lean), [`VirtualPricing.lean`](lean/VirtualPricing.lean) |
| 13 | [Name the adversary; oracle lower bound](13-benchmarks-and-oracle-hardness.md) | 2–3, 12 | [`Benchmarks.lean`](lean/Benchmarks.lean) |
| 14 | [Defend the mechanisms; the RSOP frontier](14-capstone-and-frontier.md) | all | [`Capstone.lean`](lean/Capstone.lean), [`Benchmarks.lean`](lean/Benchmarks.lean) |

Weeks 1–11 and 13 pair a reading and named library declarations with three exercises: compute, prove, and refute. Week 12 has five pricing exercises. Week 14 brings the two parts of the capstone together and ends with one research-frontier exercise. [`coverage.md`](coverage.md) maps every source hypothesis to the library declaration that carries it and to the tests that exercise it. [`sources.md`](sources.md) lists the editions, locators and constants.

## What the labels mean

- **Library theorem**: a declaration in `MathlibExt` or `CSLibExt`, proved with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
- **Checked**: a theorem or worked `example` in the [course Lean files](lean/) checks the solution. These files use the library definitions to compute outcomes and the library theorems to prove guarantees; the capstone also proves the conversion from rational allocations to real-valued payments.
- **Hand solution**: the argument is worked out in the lesson rather than in a course Lean file. The lesson says when a library test independently checks the same case.
- **Open (dated)**: a research question; no theorem assumes it.

## Checking the course files

From the repository root, build the imports, then run the capstone with the pinned Lean toolchain:

```sh
course=docs/teaching/algorithmic-mechanism-design/lean
lake build CSLibExt.GameTheory.SingleMindedGreedyBound CSLibExt.GameTheory.SingleMindedPayment MathlibExt.GameTheory.MechanismDesign.MaximalInRange
lake env lean -DwarningAsError=true "$course/Capstone.lean"
```

For the bids `6, 4, 4` on `{a,b}`, `{a}`, `{b}`, the output is `([0], 6, 8)`: winning bidders, realized welfare, optimal welfare. The same file checks the winning payment `4√2` and the effect of changing the reported bundle or bid.

To reuse the capstone in another Lean file, compile it once and put that build directory on the import path:

```sh
course=docs/teaching/algorithmic-mechanism-design/lean
mkdir -p .lake/course-examples
lake env lean --root="$course" -o .lake/course-examples/Capstone.olean "$course/Capstone.lean"
LEAN_PATH="$PWD/.lake/course-examples${LEAN_PATH:+:$LEAN_PATH}" lake env lean --stdin <<'LEAN'
import Capstone
open AlgorithmicMechanismDesign.Capstone
#check losPrice_eq
#check MovingMenu.profitable_lie
LEAN
```

A passing library build alone does not check these ten solution files. To check them all, including the two-item virtual-pricing example, run:

```sh
course=docs/teaching/algorithmic-mechanism-design/lean
awk '$1 == "import" || $2 == "import" {print $NF}' "$course"/*.lean | sort -u | xargs lake build || exit 1
for file in "$course"/*.lean; do
  lake env lean -DwarningAsError=true "$file" || exit 1
done
```

## Assessment

30% computed exercises run through the actual mechanism; 30% proofs; 15% refutations that remove one hypothesis and exhibit the failure; 25% the week 14 defense.
