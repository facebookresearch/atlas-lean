# Week 14. Defend the mechanisms

**Status:** the capstone is checked in [`lean/Capstone.lean`](lean/Capstone.lean); the frontier exercise's two-bid cases are checked in [`lean/Benchmarks.lean`](lean/Benchmarks.lean); the general question is **open (dated below)**.

**Objectives.** Reproduce a market, its prices and its misreports from the actual implementation. Present a report-dependent menu counterexample on its own alternatives. For each theorem of the course, name one hypothesis whose removal invalidates the result or changes the benchmark, and exhibit the failure. Separate a literature bound from a proof.

**Prerequisites.** All earlier weeks. Declarations: `Cslib.GameTheory.SingleMinded.losUtility_le_truthful`, `Cslib.GameTheory.SingleMinded.optWelfare_le_sqrt_card_mul_greedyWelfare`, `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.IsMaximalInRange.grovesPayment_truthful`, `MathlibExt.GameTheory.MechanismDesign.RandomSampling.expectedRevenue`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.F2`.

## Capstone

One file imports the library modules and nothing from their tests.

- **Part I (the greedy auction).** The market of week 8. The kernel evaluates the scan and the optimum over exact rationals; a cast lemma transfers the winners to real bids, because the real ranking keys are the casts of the rational ones. From there the price `4√2` is derived from the executed removal run, and the general threshold theorems decide every deviation: equality under both priorities, the underbid `5`, the overbid `7`, the request `{a}` alone, and every nonempty report at once. Theorems: `winners_eq`, `optWelfare_eq`, `losPrice_eq`, `wins_at_price`, `loses_at_price_reversed`, `underbid_utility`, `shrink_utility`, `no_profitable_report`, `density_multiplier_overcharges`.
- **Part II (a moving menu).** Three alternatives, two-element menus, one agent, values `0, 1, 5`. The rule maximizes exactly in every menu, the lie moves the menu, utility rises from `1` to `5` at Groves price `0`; no fixed range makes it MIR; freezing the menu restores truthfulness through the library theorem. Theorems: `MovingMenu.rule_isMaximalInMenu`, `MovingMenu.profitable_lie`, `MovingMenu.not_isIncentiveCompatible`, `MovingMenu.not_isMaximalInRange`, `MovingMenu.fixed_lie_unprofitable`.

What each week's refutation removes or changes: a nonzero value (week 1), the convention `α ≥ 1` (week 2), enough queries (week 3), monotonicity (week 4), bundle monotonicity (week 5), the square-root ranking (week 6), the claim of a factor below `√m` (week 7), the square-root price multiplier (week 8), a capacity small in its numeric value rather than its bit length (week 9), individual fit (week 10), a fixed range and the coupling of outcomes at different reports for a fixed random seed (week 11), welfare in place of revenue and a report-independent price (week 12), normalization (week 13).

## Research frontier: the exact RSOP factor (literature check, 4 December 2026)

Fix any finite profile of nonnegative unit-demand bids for an unlimited-supply, zero-cost digital good. Assign each bidder independently to one of two samples with equal probability. Compute an optimal single price of each nonempty sample, the largest revenue-maximizing bid of that sample, and offer it to the other sample; a bidder offered `p` buys iff `p` is at most its bid, and an empty sample posts no price. Does `F⁽²⁾(v) ≤ 4 · E[RSOP(v)]` hold for every such profile? The object is RSOP itself, not the best competitive auction among all truthful mechanisms. Alaei, Malekian and Srinivasan prove the factor `4` for profiles with at least six winners at the optimal price and `4.68` in general; their tie and sampling conventions must be compared with the ones above before either bound is transferred to this exact mechanism. The library states the question as `MathlibExt.GameTheory.MechanismDesign.RandomSampling.FourfoldBound`, a definition that is never a hypothesis.

**Exercise (compute, then prove).** For two distinct bids `x > y > 0`, a split yields `y` and an unsplit pair yields nothing; for equal bids both cross-offers sell. Compute the profile `(10, 3)` and the profile `(4, 4)`.

*Solution.* `(10, 3)`: `E[RSOP] = 3/2`, a quarter of `F⁽²⁾ = 6`, so no factor smaller than `4` can hold in general. `(4, 4)`: `E[RSOP] = 4`, half of `F⁽²⁾ = 8`. With at most two bidders and nonnegative bids the fourfold bound holds. Checked: `ex14_frontier_distinct`, `ex14_frontier_equal`, `ex14_frontier_small` in `Benchmarks.lean`, from `MathlibExt.GameTheory.MechanismDesign.RandomSampling.expectedRevenue_of_lt`, `MathlibExt.GameTheory.MechanismDesign.RandomSampling.expectedRevenue_of_eq` and `MathlibExt.GameTheory.MechanismDesign.RandomSampling.fourfold_of_card_le_two`. Every realization of RSOP is DSIC and the mixture is universally truthful (`MathlibExt.GameTheory.MechanismDesign.RandomSampling.rsop_isUniversallyTruthful`); neither fact bears on the open factor.

**Why nonnegative bids?** The two-bid revenue formula itself allows arbitrary real bids. For `(-1, -1)`, the two separated outcomes each pay out `2`, while the unsplit outcomes earn zero: expected receipts are `−1`. The benchmark can choose not to sell. Hence its nonnegative revenue cannot be at most four times `−1`. The signed example at the end of `Benchmarks.lean` checks the failure; it does not refute the conjecture on its stated domain.

Back to the [course page](README.md).
