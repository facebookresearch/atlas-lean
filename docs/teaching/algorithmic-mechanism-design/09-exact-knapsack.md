# Week 9. Solve the exact problem

**Status:** library theorems; all exercises checked in [`lean/Knapsack.lean`](lean/Knapsack.lean).

**Objectives.** Run the bottom-up zero-one knapsack program and reconstruct the chosen original indices. Count its cost exactly in the cell model and explain why it is pseudopolynomial. Turn the exact optimizer into a truthful single-parameter auction: a report-independent tie rule, monotone allocation, critical bids from the actual solver.

**Prerequisites.** Weeks 2 and 4. Declarations: `Cslib.Algorithms.Lean.TimeM.Knapsack.Item`, `Cslib.Algorithms.Lean.TimeM.Knapsack.Feasible`, `Cslib.Algorithms.Lean.TimeM.Knapsack.solve`, `Cslib.Algorithms.Lean.TimeM.Knapsack.solve_correct`, `Cslib.Algorithms.Lean.TimeM.Knapsack.solve_time`.

**Reading.** CS364A Lecture 4, §§1.1–1.4; DPV §6.4.

## Lesson

With natural weights, capacity `W` and natural bids, fill the include/exclude table row by row. Each row reads only the previous one, so every item is used at most once, zero weights included. The cost is `n(W + 1) + n` ticks. For positive `W` this is at most `3nW`; doubling a positive capacity adds one bit to its encoding and `nW` cells.

The item positions are linearly ordered. On an include/exclude tie the program excludes the later item. Compared with any *different* optimal set, the returned set excludes the largest position where the two differ. With partially ordered indices there need not be a largest difference. The general predicate `LaterExcludedFirst S T` asks instead that each item in `S` but not `T` have a strictly later witness in `T` but not `S`.

Exact maximization is monotone in each bidder's bid whatever its tie rule. For an individually fitting item, the critical bid is the least natural bid at which the solver selects it. An oversized item can never win and is never charged.

Natural bids make the threshold discrete: a bidder excluded at a tie loses at the tie value and wins first one unit above it. A loser gets zero utility. A winner gets its true value minus its critical payment, as a signed integer: a bidder whose *true value* equals the critical bid gets zero, but one that merely *reports* the critical bid can lose money.

**Library results.**

- `Cslib.Algorithms.Lean.TimeM.Knapsack.solve_correct`, `Cslib.Algorithms.Lean.TimeM.Knapsack.solve_laterExcludedFirst`, `Cslib.Algorithms.Lean.TimeM.Knapsack.eq_of_laterExcludedFirst`.
- `Cslib.Algorithms.Lean.TimeM.Knapsack.solve_time`, `Cslib.Algorithms.Lean.TimeM.Knapsack.solve_time_le_three_mul`.
- `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.winners`, `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.winners_feasible`, `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.winners_optimal`, `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.eq_winners_iff`.
- `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.mem_winners_mono`, `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.critical`, `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.critical_update`, `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.mem_winners_update_iff`.
- `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.truthful`, `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.utility_truthful_nonneg`.
- `Cslib.Algorithms.Lean.TimeM.Knapsack.Auction.solve_time_not_polynomial`.

## Exercises

**9.1 (compute).** Capacity `5`, items `(weight, value) = (2, 3), (3, 5), (5, 7)`. Find the chosen items, the optimum, the cost; run zero capacity with a zero-weight item, and all-zero bids.

*Solution.* Items `0, 1`, value `8`, not the single item worth `7`; `3·6 + 3 = 21` ticks. At capacity `0` only the zero-weight bidder wins; with all bids zero nothing is selected, since every inclusion ties with exclusion. Checked: `ex9_1_solve`, `ex9_1_ticks`, `ex9_1_boundaries`.

**9.2 (prove).** Find bidder `2`'s critical bid and check utilities at the cutoff.

*Solution.* At bid `8`, `{0, 1}` and `{2}` tie and the program excludes the later index, so bidder `2` loses; at `9` it wins; by the threshold theorem the critical bid is `9`. A bidder with value `9` gets `0` winning at `9` or losing at `8`. A bidder with value `7` that reports `9` wins, pays `9` and gets `−2`, against `0` from the truth. Checked: `ex9_2_critical`, `ex9_2_value_at_cutoff`, `ex9_2_truthful`.

**9.3 (refute).** Show the cost is not polynomial in the bit length of the capacity.

*Solution.* `log₂ 10 = log₂ 5 + 1`, while the cost grows by `3·5`; `solve_time_not_polynomial` beats every polynomial bound. Checked: `ex9_3_pseudopolynomial`, `ex9_3_not_polynomial`.

Next: [week 10](10-approximate-knapsack.md).
