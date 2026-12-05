# Week 10. Recover a constant factor

**Status:** library theorems; all exercises checked in [`lean/Knapsack.lean`](lean/Knapsack.lean).

**Objectives.** Run the greedy knapsack rule literally: sort by decreasing density with a fixed index priority, take the maximal fitting prefix and stop at the first item that does not fit, return the better of the prefix and the best single bidder, the prefix on a tie. Prove feasibility under individual fit, the factor two from the actual order, and monotonicity in each bid; derive DSIC with critical payments.

**Prerequisites.** Weeks 4 and 9. Declarations: `MathlibExt.GameTheory.MechanismDesign.CriticalBid.dsic`, `myerson_monotone`, `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.winners`.

**Reading.** Mu’alem and Nisan, “Multi Unit Auctions,” Theorem 5: Apx-MUA chooses between a value-ranked greedy allocation and a density-ranked one, with critical-value payments. This lesson uses the variant in CS364A Lecture 4, §2.2, Thm. 2.1 and Exercise 18: stop at the first misfit and compare the prefix with the single highest bidder.

## Lesson

Weights are public and strictly positive, bids nonnegative. A bidder is in the prefix exactly when it and all higher-priority bidders fit together. If the scan stops at `f`, every feasible set has total bid at most the prefix plus `f`: bidders outside the prefix have density at most `f`'s, and the prefix with `f` overfills the capacity. The singleton safeguard covers `f`. No fractional relaxation or fractional-optimality hypothesis is used. Without individual fit the safeguard can return an infeasible singleton. The natural-value solver `KnapsackDensityHalf` filters oversized items before both choices; the auction here does not. A critical bid is an infimum, not necessarily a winning report. With two unit weights, capacity one and bidder `0` bidding `10`, bidder `1` loses at `10` and wins strictly above it.

The external EconCSLib `v0.1.0` statement `KnapsackAuction.integralGreedy_halfApprox_dpOptimal` assumes fractional optimality and bounds a maximum of two values; it is a different theorem, not imported here ([sources](sources.md#external-formal-comparison)).

**Library results** (namespace `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction`).

- `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.densityOrder`, `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.greedyPrefix`, `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.highestBidder`, `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.allocation`.
- `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.mem_greedyPrefix_iff`, `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.sum_le_prefix_add`: the exchange bound.
- `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.allocation_feasible`, `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.sum_le_two_mul_allocation`, `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.feasible_and_two_approx`: Thm. 2.1.
- `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.mem_allocation_mono`: Exercise 18.
- `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.dsic`, `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.utility_truthful_nonneg`: over the reals, with `CriticalBid.payment` on the actual winning reports.
- `Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction.two_mul_allocation_ge_value`: against the exact program.

## Exercises

**10.1 (compute).** Capacity `10`, items `(1, 2)` and `(10, 10)`: compute the prefix, the optimum and the returned set. Run the rule on the week 9 market.

*Solution.* The prefix is bidder `0` with welfare `2`; the optimum is `10`; the rule returns `{1}`. On the week 9 market the density order is `1, 0, 2` and the rule returns the optimum `{0, 1}`. Checked: `ex10_1_guard`, `ex10_1_week9`.

**10.2 (prove).** Apply feasibility and the factor two; compare with the exact program; find bidder `0`'s threshold against `(10, 10)`.

*Solution.* `feasible_and_two_approx`; `two_mul_allocation_ge_value` gives `8 ≤ 2 · 8`. Bidder `0` loses at `9` and wins at `10`, where the prefix `{0}` has total `10`, tying the highest bid, and the prefix wins ties. Checked: `ex10_2_two_approx`, `ex10_2_vs_exact`, `ex10_2_threshold`.

**10.3 (refute).** Drop individual fit.

*Solution.* With `(1, 2)` and `(11, 100)` at capacity `10`, the scan stops immediately and the rule returns the oversized bidder `{1}`, which does not fit. Checked: `ex10_3_oversized`.

Next: [week 11](11-maximal-in-range.md).
