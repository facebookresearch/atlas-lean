# Week 5. Allow a second lie

**Status:** library theorems; all exercises checked in [`lean/Incentives.lean`](lean/Incentives.lean).

**Objectives.** Model a single-minded bidder whose request and value are both private. State exact award, zero losing payment and the critical winning price. Prove that monotonicity in the bid and under shrinking a nonempty request give nested thresholds and truthfulness over both coordinates. Show that truthfulness for each fixed request is not enough.

**Prerequisites.** Weeks 1 and 4. Declarations: `MathlibExt.GameTheory.MechanismDesign.SingleMinded.value`, `MathlibExt.GameTheory.MechanismDesign.CriticalBid.truthful`, `MathlibExt.GameTheory.MechanismDesign.CriticalBid.cutoff`.

**Reading.** LOS §§5 and 9, Thm. 9.6; AGT §11.2.

## Lesson

Fix the other reports. The true request `T` is nonempty, and winning bids are restricted to nonnegative bids. A winner receives exactly the *reported* request `S` and pays its critical price; a loser receives nothing and pays zero. For `W` the winning bids for `T`, truthful utility is `v · 1{v ∈ W}` minus the critical payment at `v`. The valuation has free disposal for `v ≥ 0`: a larger award cannot hurt the bidder. A signed value need not have that property.

Bid monotonicity makes every bid strictly above the cutoff win when the request can win at all. Bundle monotonicity makes a nonempty subrequest no more expensive than a larger request that can win. With the stated award and payment rules, these conditions suffice for truthfulness over both reports. Monotone allocation alone does not suffice: if every nonnegative bid gets its request but pays its bid, a bidder worth `2` gains by reporting `1` for the same bundle.

**Library results** (namespace `MathlibExt.GameTheory.MechanismDesign.SingleMinded`).

- `MathlibExt.GameTheory.MechanismDesign.SingleMinded.winSet`, `MathlibExt.GameTheory.MechanismDesign.SingleMinded.criticalPrice`, `MathlibExt.GameTheory.MechanismDesign.SingleMinded.allocation`, `MathlibExt.GameTheory.MechanismDesign.SingleMinded.payment`, `MathlibExt.GameTheory.MechanismDesign.SingleMinded.utility`.
- `MathlibExt.GameTheory.MechanismDesign.SingleMinded.BidMonotone`, `MathlibExt.GameTheory.MechanismDesign.SingleMinded.BundleMonotone`.
- `MathlibExt.GameTheory.MechanismDesign.SingleMinded.allocation_eq_self_or_eq_empty`, `MathlibExt.GameTheory.MechanismDesign.SingleMinded.payment_of_notMem`, `MathlibExt.GameTheory.MechanismDesign.SingleMinded.payment_of_mem`.
- `MathlibExt.GameTheory.MechanismDesign.SingleMinded.criticalPrice_le_criticalPrice`: nested thresholds.
- `MathlibExt.GameTheory.MechanismDesign.SingleMinded.value_allocation_eq_zero`: an award missing part of the true request is worth zero.
- `MathlibExt.GameTheory.MechanismDesign.SingleMinded.utility_le_truthful`: LOS Thm. 9.6; `MathlibExt.GameTheory.MechanismDesign.SingleMinded.truthful_utility_nonneg`: individual rationality.

## Exercises

**5.1 (compute).** Two goods. A rule posts fixed thresholds `3` for `{a}` and `1` for `{a, b}`. For the true type `({a}, 5)` compute the truthful utility and the utility of reporting `({a, b}, 5)`. Check that each fixed request is a truthful critical-bid rule.

*Solution.* Truthful: win `{a}`, pay `3`, utility `2`. Enlarged: win `{a, b} ⊇ {a}`, pay `1`, utility `4`. Each request's winning set is `[c, ∞)`, so `CriticalBid.truthful` applies request by request. Checked: `ex5_1_enlargement`, `ex5_1_fixed_bundle_truthful`.

**5.2 (prove).** For the rule pricing each request at its size, prove that no report beats the truth for the type `({a, b}, 5)`; show that an incomparable report has gross value zero.

*Solution.* A subset is no larger, so the rule is bundle monotone and bid monotone; apply `utility_le_truthful`. For `({a}, 5)` reporting `{b}`, the award is `{b}` or `∅`, neither containing `{a}`. Checked: `ex5_2_by_size`, `ex5_2_incomparable`.

**5.3 (refute).** Show the reversed rule of 5.1 is not bundle monotone.

*Solution.* If it were, `utility_le_truthful` would forbid the profitable enlargement `4 > 2`. Checked: `ex5_3_not_bundleMonotone`.

Next: [week 6](06-greedy-allocation.md).
