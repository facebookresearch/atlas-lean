/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.UniformSparsestCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for uniform sparsest cut and the Goemans–Linial relaxation

The main instance has two vertices with off-diagonal capacity `3` and the squared-distance
matrix `d` with off-diagonal entries `1`. Its single unordered pair has pair sum `1`, so `d` is
feasible while the zero matrix is not, each singleton cut has ratio `3`, and both `OPT` and
`glValue` are `3`. Further cases: the empty and the full cut have ratio `0`, a pair sum counts
each unordered pair once on three vertices, a distance matrix that breaks a triangle inequality
is not of negative type, and on one vertex both infima are over empty sets and are `0`.
-/

namespace CSLibExtTest.Algorithms.Lean.Approximation.UniformSparsestCut

open Cslib.Algorithms.Lean.UniformSparsestCut

/-- Off-diagonal entries `a`, zero diagonal. -/
noncomputable def offDiag {n : ℕ} (a : ℝ) : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else a

/-- Two vertices joined by capacity `3`. -/
noncomputable def C₂ : Capacity 2 where
  cap := offDiag 3
  nonneg i j := by unfold offDiag; split_ifs <;> norm_num
  symm i j := by unfold offDiag; split_ifs with h h' h' <;> simp_all [eq_comm]
  diagonal i := by simp [offDiag]

theorem pairSum_two (f : Fin 2 → Fin 2 → ℝ) : pairSum f = f 0 1 := by
  simp [pairSum, Fin.sum_univ_two]

/-- On two vertices the single unordered pair is counted once. -/
example : pairSum (offDiag 1 : Fin 2 → Fin 2 → ℝ) = 1 := by
  simp [pairSum_two, offDiag]

/-- On three vertices the pair sum counts the three unordered pairs once each, not the six
ordered ones. -/
example : pairSum (offDiag 1 : Fin 3 → Fin 3 → ℝ) = 3 := by
  simp [pairSum, Fin.sum_univ_three, offDiag]
  norm_num

/-- The two points `0` and `e₀` of the plane realize the off-diagonal-`1` matrix. -/
theorem negativeType_offDiag_one : NegativeType (offDiag 1 : Fin 2 → Fin 2 → ℝ) := by
  refine ⟨⟨fun i => if i = 0 then 0 else EuclideanSpace.single 0 1, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [offDiag, PiLp.norm_single]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [offDiag]

theorem feasible_offDiag_one : Feasible (offDiag 1 : Fin 2 → Fin 2 → ℝ) :=
  ⟨negativeType_offDiag_one, by simp [pairSum_two, offDiag]⟩

/-- The zero matrix is of negative type but has pair sum `0`, so it is not feasible. -/
example : ¬ Feasible (fun _ _ => (0 : ℝ) : Fin 2 → Fin 2 → ℝ) := by
  rintro ⟨-, h⟩
  simp [pairSum_two] at h

/-- Squared distances `1, 1, 4` on three vertices break the triangle inequality at the middle
vertex, so they are not of negative type. -/
example : ¬ NegativeType (fun i j : Fin 3 =>
    if i = j then (0 : ℝ) else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 4 else 1) := by
  rintro ⟨-, h⟩
  have := h 0 1 2
  norm_num at this

theorem compl_zero : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide

theorem compl_one : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide

theorem cutRatio_zero : cutRatio C₂ {0} = 3 := by
  simp [cutRatio, compl_zero, C₂, offDiag]
  norm_num

theorem cutRatio_one : cutRatio C₂ {1} = 3 := by
  simp [cutRatio, compl_one, C₂, offDiag]
  norm_num

/-- The empty cut and the full cut have ratio `0`. -/
example : cutRatio C₂ ∅ = 0 := by simp [cutRatio]

example : cutRatio C₂ Finset.univ = 0 := by simp [cutRatio]

theorem nonempty_proper_two (B : Finset (Fin 2)) (h₁ : B.Nonempty) (h₂ : B ≠ Finset.univ) :
    B = {0} ∨ B = {1} := by
  revert B; decide

/-- The optimum over the two singleton cuts is `3`. -/
example : OPT C₂ = 3 := by
  have : {r | ∃ B : Finset (Fin 2), B.Nonempty ∧ B ≠ Finset.univ ∧ r = cutRatio C₂ B} = {3} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨B, h₁, h₂, rfl⟩
      rcases nonempty_proper_two B h₁ h₂ with rfl | rfl
      · exact cutRatio_zero
      · exact cutRatio_one
    · rintro rfl
      exact ⟨{0}, by simp, by decide, cutRatio_zero.symm⟩
  rw [OPT, this, csInf_singleton]

/-- Every feasible matrix on two vertices has weighted pair sum `3 * 1`, so the relaxation value
is `3`. -/
example : glValue C₂ = 3 := by
  have : {r | ∃ d : Fin 2 → Fin 2 → ℝ, Feasible d ∧
      r = pairSum (fun i j => C₂.cap i j * d i j)} = {3} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, ⟨-, h⟩, rfl⟩
      rw [pairSum_two] at h ⊢
      simp [C₂, offDiag, h]
    · rintro rfl
      exact ⟨offDiag 1, feasible_offDiag_one, by simp [pairSum_two, C₂, offDiag]⟩
  rw [glValue, this, csInf_singleton]

/-- One vertex, with its only (zero) capacity. -/
noncomputable def C₁ : Capacity 1 where
  cap _ _ := 0
  nonneg _ _ := le_rfl
  symm _ _ := rfl
  diagonal _ := rfl

/-- On one vertex no cut is nonempty and proper, so `OPT` is `0`. -/
example : OPT C₁ = 0 := by
  have : {r | ∃ B : Finset (Fin 1), B.Nonempty ∧ B ≠ Finset.univ ∧ r = cutRatio C₁ B} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨B, h₁, h₂, -⟩
    exact h₂ (Finset.eq_univ_of_card B (le_antisymm (Finset.card_le_univ B)
      (by simpa using h₁.card_pos)))
  rw [OPT, this, Real.sInf_empty]

/-- On one vertex every pair sum is `0`, so nothing is feasible and `glValue` is `0`. -/
example : glValue C₁ = 0 := by
  have : {r | ∃ d : Fin 1 → Fin 1 → ℝ, Feasible d ∧
      r = pairSum (fun i j => C₁.cap i j * d i j)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨d, ⟨-, h⟩, -⟩
    simp [pairSum] at h
  rw [glValue, this, Real.sInf_empty]

end CSLibExtTest.Algorithms.Lean.Approximation.UniformSparsestCut
