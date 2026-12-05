# Week 7. Charge the comparator, not the bids that lost

**Status:** library theorems; all exercises checked in [`lean/Greedy.lean`](lean/Greedy.lean).

**Objectives.** With `m` goods, prove `OPT ≤ √m · ALG` for the greedy rule when listed bidders have nonempty requests and nonnegative bids. The bound holds for every feasible comparator drawn from the priority list, not just one optimizer. Exhibit a family attaining the factor for every `m ≥ 1`, with rational bids when `m = k²`. Distinguish tightness for this rule from a computational lower bound for all rules.

**Prerequisites.** Week 6. Declarations: `Cslib.GameTheory.SingleMinded.firstBlocker_spec`, `Cslib.GameTheory.SingleMinded.blocker_outranks`, `Finset.sum_mul_sq_le_sq_mul_sq`.

**Reading.** Lehmann, O’Callaghan and Shoham (LOS), *J. ACM* (2002), Theorem 7.2. In Blumrosen and Nisan, AGT §11.2, Figure 11.1 gives the rule and Lemma 11.10 proves its welfare guarantee (pp. 273–275); Theorem 11.8 also includes incentives.

## Lesson

Charge each participating comparator bidder to a winner: itself if it wins, otherwise an earlier winner that blocks it. The charged winner ranks at least as high and shares a good. Disjointness of the comparator gives distinct shared goods for the bidders charged to one winner `w`, so there are at most `|S_w|` of them; their requests contain at most `m` goods in total. Cauchy–Schwarz then bounds their squared total bid by `m·b_w²`.

The set-packing library proves this inequality. To apply it to the auction, index bids by positions in the priority list and represent each comparator bidder by its first occurrence. Two accepted positions cannot belong to the same bidder: they would have identical nonempty requests, contradicting disjointness. Both welfare sums therefore survive the change of index, even with repeated bidders. A bidder outside the list has no such position: if two bids for one good are `1` and `100` and only the first bidder participates, the second is feasible alone but is not a valid comparator.

For the tight example, one bidder bids `c = √m` for all `m ≥ 1` goods and has first priority. Each of the other `m` bidders bids `1` for a different singleton. The scores tie: greedy gets `c`, while awarding all the singletons gives the optimum `m`. This family is derived here for the fixed tie rule, not taken from the cited upper-bound proof.

**Library results** (namespace `Cslib.GameTheory.SingleMinded`).

- `Cslib.GameTheory.SingleMinded.winners_eq_map_greedyByList` relates the lists of winners. In `Cslib.Algorithms.Lean.Approximation.GreedySetPacking`, `exists_charge_greedyPacking` gives a winning neighbor and `sq_sum_le_card_mul_sq_sum_greedyPacking` and `sum_le_sqrt_card_mul_sum_greedyPacking` give the squared and real bounds.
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
