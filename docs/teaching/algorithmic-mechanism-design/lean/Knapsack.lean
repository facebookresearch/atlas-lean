/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Approximation.KnapsackGreedyAuction
import all Mathlib.Data.List.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Weeks 9–10: knapsack, exact and approximate

Checked solutions for weeks 9 and 10. Concrete allocations run the exact dynamic program or the
approximate greedy rule. The cost and critical-bid exercises also use the solver's cost and
threshold theorems; the utility exercises check the signed payoffs from winning and losing reports.
-/

namespace AlgorithmicMechanismDesign.Knapsack

open Finset
open Cslib.Algorithms.Lean.TimeM.Knapsack
open Cslib.Algorithms.Lean.TimeM.Knapsack.Auction

/-- Public weights of the week 9 market. -/
abbrev w₀ : Fin 3 → ℕ := ![2, 3, 5]

/-- Bids of the week 9 market. -/
abbrev b₀ : Fin 3 → ℕ := ![3, 5, 7]

/-! ## Week 9. Solve the exact problem -/

/-- **Exercise 9.1 (compute).** Capacity `5`: the program selects bidders `0, 1` for value `8`,
not the single item worth `7`, at exactly `3 · 6 + 3 = 21` ticks. -/
theorem ex9_1_solve :
    winners w₀ b₀ 5 = {0, 1} ∧ (solve (market w₀ b₀) 5).ret.value = 8 ∧
      ∑ i ∈ ({2} : Finset (Fin 3)), b₀ i = 7 := by
  decide

theorem ex9_1_ticks : (solve (market w₀ b₀) 5).time = 21 := by
  rw [solve_time, length_market]

/-- Zero capacity and zero weight: only zero-weight bidders fit. -/
theorem ex9_1_boundaries :
    winners ![0, 1] ![5, 3] 0 = {0} ∧ winners w₀ ![0, 0, 0] 5 = ∅ := by
  decide

/-- **Exercise 9.2 (prove).** Bidder `2` loses at bid `8`, where `{0, 1}` and `{2}` tie and the
program excludes the later index, and wins at `9`; so its critical bid is `9`, read off the
threshold theorem rather than searched by hand. -/
theorem ex9_2_critical : critical w₀ b₀ 5 2 = 9 := by
  have h8 : 2 ∉ winners w₀ (Function.update b₀ 2 8) 5 := by decide
  have h9 : 2 ∈ winners w₀ (Function.update b₀ 2 9) 5 := by decide
  have hfit : w₀ 2 ≤ 5 := by decide
  have hle := (mem_winners_update_iff hfit 9).mp h9
  have hgt : ¬ critical w₀ b₀ 5 2 ≤ 8 := fun h ↦ h8 ((mem_winners_update_iff hfit 8).mpr h)
  omega

/-- Utility zero belongs to the *true value* at the cutoff, not to a *report* at the cutoff:
a bidder with value `9` gets `0` whether it wins at `9` or loses at `8`, while a bidder with
value `7` that reports the cutoff `9` wins, pays `9`, and gets `-2` instead of `0`. -/
theorem ex9_2_value_at_cutoff :
    utility 9 w₀ (Function.update b₀ 2 9) 5 2 = 0 ∧ utility 9 w₀ (Function.update b₀ 2 8) 5 2 = 0 ∧
      utility 7 w₀ (Function.update b₀ 2 9) 5 2 = -2 ∧
      utility 7 w₀ (Function.update b₀ 2 7) 5 2 = 0 := by
  have hc := ex9_2_critical
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [utility, payment, critical_update, hc] <;> decide

/-- Truthfulness for every value and report, from the general theorem. -/
theorem ex9_2_truthful (v r : ℕ) :
    utility v w₀ (Function.update b₀ 2 r) 5 2 ≤ utility v w₀ (Function.update b₀ 2 v) 5 2 :=
  truthful w₀ b₀ 5 2 v r

/-- **Exercise 9.3 (refute).** Doubling the capacity adds one bit to its encoding and `n W = 15`
ticks; no polynomial in the bit length bounds the cost. -/
theorem ex9_3_pseudopolynomial :
    Nat.log2 10 = Nat.log2 5 + 1 ∧
      (solve (market w₀ b₀) 10).time = (solve (market w₀ b₀) 5).time + 3 * 5 := by
  refine ⟨by decide, ?_⟩
  rw [solve_time, solve_time, length_market]

theorem ex9_3_not_polynomial (c d : ℕ) : ∃ W, c * (W.log2 + 1) ^ d < (solve (market w₀ b₀) W).time :=
  solve_time_not_polynomial _ (by decide) c d

/-! ## Week 10. Recover a constant factor -/

open Cslib.Algorithms.Lean.Approximation.KnapsackGreedyAuction

/-- **Exercise 10.1 (compute).** Capacity `10`, items `(1, 2)` and `(10, 10)`: the density
prefix is bidder `0` alone with welfare `2`; the optimum is `10`; the guarded rule returns the
singleton of bidder `1`. -/
theorem ex10_1_guard :
    greedyPrefix ![1, 10] (![2, 10] : Fin 2 → ℕ) 10 = {0} ∧
      (solve (market ![1, 10] ![2, 10]) 10).ret.value = 10 ∧
      allocation ![1, 10] (![2, 10] : Fin 2 → ℕ) 10 = {1} := by
  decide

/-- On the week 9 market the greedy rule finds the optimum `{0, 1}`. -/
theorem ex10_1_week9 :
    densityOrder w₀ (b₀ : Fin 3 → ℕ) = [1, 0, 2] ∧ allocation w₀ (b₀ : Fin 3 → ℕ) 5 = {0, 1} := by
  decide

/-- **Exercise 10.2 (prove).** Feasibility and the factor two, and the comparison with the
exact program, from the general theorems. -/
theorem ex10_2_two_approx :
    ∑ i ∈ allocation ![1, 10] (![2, 10] : Fin 2 → ℕ) 10, (![1, 10] : Fin 2 → ℕ) i ≤ 10 ∧
      ∀ T : Finset (Fin 2), ∑ i ∈ T, (![1, 10] : Fin 2 → ℕ) i ≤ 10 →
        ∑ i ∈ T, (![2, 10] : Fin 2 → ℕ) i ≤
          2 * ∑ i ∈ allocation ![1, 10] (![2, 10] : Fin 2 → ℕ) 10, (![2, 10] : Fin 2 → ℕ) i :=
  feasible_and_two_approx (by decide) (by decide) 10 (by decide)

theorem ex10_2_vs_exact :
    (solve (market w₀ b₀) 5).ret.value ≤ 2 * ∑ i ∈ allocation w₀ (b₀ : Fin 3 → ℕ) 5, b₀ i :=
  two_mul_allocation_ge_value (by decide) b₀ 5

/-- The threshold of bidder `0` against `(10, 10)` is `10`: at `10` its prefix ties the highest
bid, which is its own, and the prefix wins the tie. -/
theorem ex10_2_threshold :
    0 ∉ allocation ![1, 10] (Function.update (![2, 10] : Fin 2 → ℕ) 0 9) 10 ∧
      0 ∈ allocation ![1, 10] (Function.update (![2, 10] : Fin 2 → ℕ) 0 10) 10 := by
  decide

/-- **Exercise 10.3 (refute).** Without individual fit the guarded rule is infeasible: the
oversized high bidder `(11, 100)` is returned at capacity `10`. -/
theorem ex10_3_oversized :
    allocation ![1, 11] (![2, 100] : Fin 2 → ℕ) 10 = {1} ∧ ¬ (11 ≤ 10) := by
  decide

end AlgorithmicMechanismDesign.Knapsack
