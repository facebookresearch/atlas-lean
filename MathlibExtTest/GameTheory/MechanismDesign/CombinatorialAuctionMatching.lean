/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-! ### Values of unit-demand valuations -/

/-- Two bidders compete for item `0`, which both value at `3`. Bidder `0` values item `1` at
`2`; bidder `1` gives item `1` weight `0`. -/
private def conflictW : Fin 2 → Fin 2 → ℝ :=
  ![![3, 2], ![3, 0]]

example : unitDemand (conflictW 0) {0, 1} = 3 := by
  norm_num [unitDemand, conflictW]

example : unitDemand (conflictW 1) {1} = 0 := by
  norm_num [unitDemand, conflictW]

example : unitDemand (conflictW 0) ∅ = 0 := unitDemand_empty _

/-- The outside option: a bundle of items of negative weight is worth `0`, not its best weight. -/
example : unitDemand (fun _ : Fin 2 => (-1 : ℝ)) {0, 1} = 0 := by
  norm_num [unitDemand]

/-! ### The conflicting instance, checked by enumeration -/

private theorem finset_fin_two_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  revert S; decide

private theorem disjoint_zero_one {A : Fin 2 → Finset (Fin 2)}
    (hA : Set.univ.PairwiseDisjoint A) : Disjoint (A 0) (A 1) :=
  hA (Set.mem_univ _) (Set.mem_univ _) (by decide)

/-- Every feasible allocation of the conflicting instance has unit-demand welfare at most `5`.
Checked over all sixteen assignments of bundles, without the matching theorem. -/
private theorem conflict_welfare_le (A : Fin 2 → Finset (Fin 2))
    (hA : Set.univ.PairwiseDisjoint A) : unitDemandWelfare conflictW A ≤ 5 := by
  have hd := disjoint_zero_one hA
  simp only [unitDemandWelfare, Fin.sum_univ_two]
  rcases finset_fin_two_cases (A 0) with h0 | h0 | h0 | h0 <;>
  rcases finset_fin_two_cases (A 1) with h1 | h1 | h1 | h1 <;>
  rw [h0, h1] at hd ⊢ <;>
  first
    | (exfalso; revert hd; decide)
    | norm_num [unitDemand, conflictW]

/-- Every matching of the conflicting instance has weight at most `5`, again by enumeration. -/
private theorem conflict_matchingWeight_le (B : Fin 2 → Finset (Fin 2)) (hB : IsMatching B) :
    matchingWeight conflictW B ≤ 5 := by
  have hd := disjoint_zero_one hB.1
  have hc0 := hB.2 0
  have hc1 := hB.2 1
  simp only [matchingWeight, Fin.sum_univ_two]
  rcases finset_fin_two_cases (B 0) with h0 | h0 | h0 | h0 <;>
  rcases finset_fin_two_cases (B 1) with h1 | h1 | h1 | h1 <;>
  rw [h0, h1] at hd ⊢ <;> rw [h0] at hc0 <;> rw [h1] at hc1 <;>
  first
    | (exfalso; revert hd; decide)
    | (exfalso; revert hc0; decide)
    | (exfalso; revert hc1; decide)
    | norm_num [conflictW]

/-- The optimum swaps the contested item: bidder `1` takes item `0`, bidder `0` item `1`. -/
private def swapAllocation : Fin 2 → Finset (Fin 2) := ![{1}, {0}]

private theorem swapAllocation_isMatching : IsMatching swapAllocation := by
  refine ⟨?_, fun i => by fin_cases i <;> simp [swapAllocation]⟩
  intro i _ j _ hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | simp [swapAllocation, Function.onFun]

example : unitDemandWelfare conflictW swapAllocation = 5 := by
  norm_num [unitDemandWelfare, unitDemand, conflictW, swapAllocation, Fin.sum_univ_two]

/-- Both optima are `5`, each established directly. -/
example : IsGreatest (unitDemandWelfare conflictW '' {A | Set.univ.PairwiseDisjoint A}) 5 :=
  ⟨⟨swapAllocation, swapAllocation_isMatching.1, by
      norm_num [unitDemandWelfare, unitDemand, conflictW, swapAllocation, Fin.sum_univ_two]⟩,
    by rintro _ ⟨A, hA, rfl⟩; exact conflict_welfare_le A hA⟩

example : IsGreatest (matchingWeight conflictW '' {B | IsMatching B}) 5 :=
  ⟨⟨swapAllocation, swapAllocation_isMatching, by
      norm_num [matchingWeight, conflictW, swapAllocation, Fin.sum_univ_two]⟩,
    by rintro _ ⟨B, hB, rfl⟩; exact conflict_matchingWeight_le B hB⟩

/-- Giving the contested item to both bidders is infeasible. -/
example : ¬ Set.univ.PairwiseDisjoint (![{0}, {0}] : Fin 2 → Finset (Fin 2)) := fun h => by
  have := disjoint_zero_one h
  revert this; decide

/-- Bidder `0` takes both items: welfare `3`. The reduction keeps item `0` only, and the theorem
returns a matching inside these bundles with the same weight. -/
private def greedyAllocation : Fin 2 → Finset (Fin 2) := ![{0, 1}, ∅]

private theorem greedyAllocation_disjoint : Set.univ.PairwiseDisjoint greedyAllocation := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | simp [greedyAllocation, Function.onFun]

example : unitDemandWelfare conflictW greedyAllocation = 3 := by
  norm_num [unitDemandWelfare, unitDemand, conflictW, greedyAllocation, Fin.sum_univ_two]

example : matchingWeight conflictW ![{0}, ∅] = 3 := by
  norm_num [matchingWeight, conflictW, Fin.sum_univ_two]

example : ∃ B, IsMatching B ∧ (∀ i, B i ⊆ greedyAllocation i) ∧
    matchingWeight conflictW B = 3 := by
  obtain ⟨B, hB, hsub, hw⟩ := exists_isMatching_subset_eq conflictW greedyAllocation_disjoint
  refine ⟨B, hB, hsub, hw.trans ?_⟩
  norm_num [unitDemandWelfare, unitDemand, conflictW, greedyAllocation, Fin.sum_univ_two]

/-- The theorem transfers the optimum `5` from allocations to matchings. -/
example : IsGreatest (matchingWeight conflictW '' {B | IsMatching B}) 5 :=
  (isGreatest_unitDemandWelfare_iff conflictW 5).1
    ⟨⟨swapAllocation, swapAllocation_isMatching.1, by
      norm_num [unitDemandWelfare, unitDemand, conflictW, swapAllocation, Fin.sum_univ_two]⟩,
    by rintro _ ⟨A, hA, rfl⟩; exact conflict_welfare_le A hA⟩

/-! ### Negative weights: the converse inequality is strict -/

private def negW : Fin 1 → Fin 1 → ℝ := fun _ _ => -1

private theorem single_isMatching : IsMatching (fun _ : Fin 1 => ({0} : Finset (Fin 1))) :=
  ⟨fun i _ j _ hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp⟩

example : matchingWeight negW (fun _ => {0}) = -1 := by
  norm_num [matchingWeight, negW]

example : unitDemandWelfare negW (fun _ => {0}) = 0 := by
  norm_num [unitDemandWelfare, unitDemand, negW]

example : matchingWeight negW (fun _ => {0}) < unitDemandWelfare negW (fun _ => {0}) := by
  norm_num [matchingWeight, unitDemandWelfare, unitDemand, negW]

/-- With only a negative edge, the empty matching is optimal and the optimum is `0`. -/
example : IsGreatest (matchingWeight negW '' {B | IsMatching B}) 0 := by
  refine ⟨⟨fun _ => ∅, isMatching_empty, by simp [matchingWeight]⟩, ?_⟩
  rintro _ ⟨B, -, rfl⟩
  have : ∀ S : Finset (Fin 1), S = ∅ ∨ S = {0} := by decide
  rcases this (B 0) with h | h <;> norm_num [matchingWeight, negW, h]

/-! ### Empty markets -/

/-- No goods: every allocation is empty and the optimum is `0`. -/
example (w : Fin 3 → Fin 0 → ℝ) :
    IsGreatest (unitDemandWelfare w '' {A | Set.univ.PairwiseDisjoint A}) 0 := by
  refine ⟨⟨fun _ => ∅, pairwiseDisjoint_const_empty, by simp [unitDemandWelfare]⟩, ?_⟩
  rintro _ ⟨A, -, rfl⟩
  have : ∀ i, A i = ∅ := fun i => Finset.eq_empty_of_isEmpty (A i)
  simp [unitDemandWelfare, this]

/-- No bidders: the matching weight is an empty sum, so its maximum is `0`. -/
example (w : Fin 0 → Fin 2 → ℝ) : IsGreatest (matchingWeight w '' {B | IsMatching B}) 0 := by
  refine ⟨⟨fun _ => ∅, isMatching_empty, by simp [matchingWeight]⟩, ?_⟩
  rintro _ ⟨B, -, rfl⟩
  simp [matchingWeight]

/-! ### Zero weights -/

/-- An item of weight `0` may be kept or dropped; both are matchings of the same weight. -/
example : matchingWeight conflictW ![{0}, {1}] = matchingWeight conflictW ![{0}, ∅] := by
  norm_num [matchingWeight, conflictW, Fin.sum_univ_two]
