/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.KnapsackGreedyAuction
import Mathlib.Data.Fin.VecNotation

/-!
# Greedy knapsack auction regressions

Every example runs the actual mechanism: insertion sort by density with index ties, the
stop-at-first-failure scan, and the comparison with the first highest bidder, prefix winning
ties. Bids are natural numbers here; the same definitions are instantiated at `ℝ` for `dsic`.

* Capacity `10`, items `(1, 2)` and `(10, 10)`: the prefix is bidder `0` with welfare `2`, while
  the optimum `10` is bidder `1` alone, so the prefix by itself is no 2-approximation. The
  guarded mechanism returns bidder `1`.
* An oversized high bidder `(11, 100)` makes the unfiltered singleton infeasible, so the
  individual-fit hypothesis of `allocation_feasible` is needed.
* Equal densities follow the index; a prefix tying the highest bid is returned.
-/

open Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction
open Cslib.Algorithms.Lean.TimeM.Knapsack

namespace KnapsackGreedyAuctionTests

/-! ### The unguarded prefix fails; the guarded rule recovers -/

example : densityOrder ![1, 10] (![2, 10] : Fin 2 → ℕ) = [0, 1] := by decide
example : greedyPrefix ![1, 10] (![2, 10] : Fin 2 → ℕ) 10 = {0} := by decide
example : highestBidder (![2, 10] : Fin 2 → ℕ) = some 1 := by decide
example : allocation ![1, 10] (![2, 10] : Fin 2 → ℕ) 10 = {1} := by decide
/-- The exact optimum is `10`, five times the prefix welfare `2`. -/
example : (solve (Auction.market ![1, 10] ![2, 10]) 10).ret.value = 10 := by decide
example : ∑ i ∈ greedyPrefix ![1, 10] (![2, 10] : Fin 2 → ℕ) 10, (![2, 10] : Fin 2 → ℕ) i = 2 := by
  decide

/-! ### Individual fit is needed for feasibility -/

/-- The scan rejects the dense oversized bidder at once and stops: the prefix is empty. -/
example : greedyPrefix ![1, 11] (![2, 100] : Fin 2 → ℕ) 10 = ∅ := by decide
example : allocation ![1, 11] (![2, 100] : Fin 2 → ℕ) 10 = {1} := by decide
example :
    ¬ ∑ i ∈ allocation ![1, 11] (![2, 100] : Fin 2 → ℕ) 10, (![1, 11] : Fin 2 → ℕ) i ≤ 10 := by
  decide

/-- Capacity zero with a positive weight: the lone bidder is returned although it does not fit. -/
example : allocation ![1] (![3] : Fin 1 → ℕ) 0 = {0} := by decide

/-- No bidders: the allocation is empty. -/
example : allocation (n := 0) ![] (![] : Fin 0 → ℕ) 7 = ∅ := by decide

/-! ### Fixed tie rules -/

/-- Equal densities `4 / 2 = 2 / 1`: index `0` goes first, so the scan stops at bidder `1`. -/
example : densityOrder ![2, 1] (![4, 2] : Fin 2 → ℕ) = [0, 1] := by decide
example : greedyPrefix ![2, 1] (![4, 2] : Fin 2 → ℕ) 2 = {0} := by decide

/-- Swapped indices: bidder `0` goes first and blocks bidder `1`; the highest bidder wins. -/
example : densityOrder ![1, 2] (![2, 4] : Fin 2 → ℕ) = [0, 1] := by decide
example : allocation ![1, 2] (![2, 4] : Fin 2 → ℕ) 2 = {1} := by decide

/-- Prefix `{0, 1}` with welfare `4` ties the highest bid `4` of bidder `2`: the prefix wins. -/
example : greedyPrefix ![1, 1, 3] (![2, 2, 4] : Fin 3 → ℕ) 3 = {0, 1} := by decide
example : highestBidder (![2, 2, 4] : Fin 3 → ℕ) = some 2 := by decide
example : allocation ![1, 1, 3] (![2, 2, 4] : Fin 3 → ℕ) 3 = {0, 1} := by decide

/-- Equal highest bids: the first index is the highest bidder. -/
example : highestBidder (![10, 10] : Fin 2 → ℕ) = some 0 := by decide

/-! ### The week 9 market -/

/-- Densities `3/2 < 5/3`, so bidder `1` goes first; the prefix `{0, 1}` is optimal here. -/
example : densityOrder ![2, 3, 5] (![3, 5, 7] : Fin 3 → ℕ) = [1, 0, 2] := by decide
example : allocation ![2, 3, 5] (![3, 5, 7] : Fin 3 → ℕ) 5 = {0, 1} := by decide

/-- All bids zero: the empty-welfare prefix is kept. -/
example : allocation ![2, 3, 5] (![0, 0, 0] : Fin 3 → ℕ) 5 = {1, 0} := by decide

/-! ### Monotonicity and the critical bid through the actual mechanism -/

/-- Against bidder `1`'s `(10, 10)`, bidder `0` of weight `1` wins exactly from bid `10`: at `10`
its prefix ties the first highest bid, which is its own. -/
example : 0 ∉ allocation ![1, 10] (Function.update (![2, 10] : Fin 2 → ℕ) 0 9) 10 := by decide
example : 0 ∈ allocation ![1, 10] (Function.update (![2, 10] : Fin 2 → ℕ) 0 10) 10 := by decide
example : 0 ∈ allocation ![1, 10] (Function.update (![2, 10] : Fin 2 → ℕ) 0 11) 10 := by decide

example (r r' : ℕ) (hr : r ≤ r')
    (h : 0 ∈ allocation ![1, 10] (Function.update (![2, 10] : Fin 2 → ℕ) 0 r) 10) :
    0 ∈ allocation ![1, 10] (Function.update (![2, 10] : Fin 2 → ℕ) 0 r') 10 :=
  mem_allocation_mono (by decide) (fun _ => Nat.zero_le _) 10 (Nat.zero_le r) hr h

/-! ### The theorems on concrete data -/

example : ∀ T : Finset (Fin 2), ∑ i ∈ T, (![1, 10] : Fin 2 → ℕ) i ≤ 10 →
    ∑ i ∈ T, (![2, 10] : Fin 2 → ℕ) i ≤ 2 * ∑ i ∈ allocation ![1, 10] (![2, 10] : Fin 2 → ℕ) 10,
      (![2, 10] : Fin 2 → ℕ) i :=
  sum_le_two_mul_allocation (by decide) (fun _ => Nat.zero_le _) 10

example : (solve (Auction.market ![2, 3, 5] ![3, 5, 7]) 5).ret.value ≤
    2 * ∑ i ∈ allocation ![2, 3, 5] (![3, 5, 7] : Fin 3 → ℕ) 5, (![3, 5, 7] : Fin 3 → ℕ) i :=
  two_mul_allocation_ge_value (by decide) _ 5

/-- The real-valued mechanism with weights `1` and `10` and capacity `10` is DSIC. -/
example : DSIC (allocReal ![1, 10] 10) (payReal ![1, 10] 10) := dsic (by decide) 10

/-- Its payments are the shared critical-bid rule on the actual winning reports. -/
example (b : Fin 2 → ℝ) : payReal ![1, 10] 10 b 0 =
    MathlibExt.GameTheory.MechanismDesign.CriticalBid.payment
      (MathlibExt.GameTheory.MechanismDesign.CriticalBid.winningReports (wins ![1, 10] 10) 0 b)
      (b 0) := rfl

end KnapsackGreedyAuctionTests
