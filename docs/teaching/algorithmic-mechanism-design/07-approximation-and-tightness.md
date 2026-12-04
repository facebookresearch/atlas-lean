# Week 7. Charge the comparator, not the bids that lost

**Status:** library theorems; all exercises checked in [`lean/Greedy.lean`](lean/Greedy.lean).

**Objectives.** Prove `OPT ≤ √m · ALG` for the greedy rule with nonempty requests and nonnegative bids, against every feasible comparator, not just one optimizer. Exhibit a family attaining the factor for every `m ≥ 1`, rational when `m = k²`. Say why this is a bound for this rule, not a computational lower bound for all rules.

**Prerequisites.** Week 6. Declarations: `Cslib.GameTheory.SingleMinded.firstBlocker_spec`, `Cslib.GameTheory.SingleMinded.blocker_outranks`, `Finset.sum_mul_sq_le_sq_mul_sq`.

**Reading.** LOS Thm. 7.2; AGT Thm. 11.8.

## Lesson

Charge each comparator bidder to a winner: itself if it wins, else its first blocker in the executed scan. The charged winner ranks at least as high and shares a good. Disjointness of the comparator makes the choice of a shared good injective on the bidders charged to one winner `w`, so at most `|S_w|` of them; together their requests have at most `m` goods. Cauchy–Schwarz then bounds their squared total bid by `m·b_w²`. The library states the bound in squared form, which holds in every ordered field, and takes the square root over the reals.

**Library results** (namespace `Cslib.GameTheory.SingleMinded`).

- `Cslib.GameTheory.SingleMinded.charge`, `Cslib.GameTheory.SingleMinded.charge_spec`, `Cslib.GameTheory.SingleMinded.card_fiber_le`, `Cslib.GameTheory.SingleMinded.sq_sum_fiber_le`.
- `Cslib.GameTheory.SingleMinded.sq_welfare_le_card_mul_sq_greedyWelfare`: `(∑_T b)² ≤ m (∑_W b)²`.
- `Cslib.GameTheory.SingleMinded.welfare_le_sqrt_card_mul_greedyWelfare`, `Cslib.GameTheory.SingleMinded.optWelfare_le_sqrt_card_mul_greedyWelfare`: LOS Thm. 7.2.
- `Cslib.GameTheory.SingleMinded.tightReq`, `Cslib.GameTheory.SingleMinded.tightBid`, `Cslib.GameTheory.SingleMinded.tightOrder`, `Cslib.GameTheory.SingleMinded.tight_optWelfare_eq_mul`, `Cslib.GameTheory.SingleMinded.sqrt_card_le_of_tight`: tightness.

## Exercises

**7.1 (compute).** On four goods let one bidder ask for everything at `2`, ahead of four unit bidders at `1`. Compute the winners, the greedy welfare, the optimum and the ratio; repeat with nine goods and bid `3`.

*Solution.* All keys are `1`; the whole bundle wins the tie and blocks everyone. Greedy `2`, optimum `4`, ratio `2 = √4`. With nine goods: greedy `3`, optimum `9`, ratio `3`. Checked: `ex7_1_tight`.

**7.2 (prove).** Apply the squared bound to the week 6 market for every feasible comparator.

*Solution.* `sq_welfare_le_card_mul_sq_greedyWelfare` with `m = 4`; the hypotheses (membership, nonempty requests, nonnegative bids) are decided on the data. Checked: `ex7_2_bound`.

**7.3 (refute).** Show that no factor below `√m` works uniformly: on nine goods the factor `2.9` fails.

*Solution.* `sqrt_card_le_of_tight` gives `3 ≤ α` for any valid factor `α`. Checked: `ex7_3_no_better_factor`.

Next: [week 8](08-critical-prices.md).
