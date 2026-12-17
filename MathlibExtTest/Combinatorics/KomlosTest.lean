/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.KomlosConstantBound
import MathlibExt.Combinatorics.LinearBeckFiala

/-!
# Clients of the Komlós bound

Uses of the Komlós bound with constant `36`, of its consequences for the Komlós constant, and of
the linear Beck–Fiala bound.
-/

open scoped BigOperators
open Komlos

namespace MathlibExtTest.KomlosBound

example : IsColouring (ofBool fun j : Fin 3 => decide (j = 0)) := isColouring_ofBool _

/-- The two columns `(1/2, 1/2)` and `(1/2, -1/2)` have norm at most `1`. -/
private noncomputable def halfMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1 / 2; 1 / 2, -1 / 2]

example : discrepancy halfMatrix ≤ 36 := by
  apply discrepancy_le_of_forall_sum_sq_le_one
  intro j
  fin_cases j <;> norm_num [halfMatrix, Fin.sum_univ_two]

example : ∃ χ : Fin 2 → ℝ, IsColouring χ ∧ ∀ i, |∑ j, halfMatrix i j * χ j| ≤ 36 := by
  have h : discrepancy halfMatrix ≤ 36 := by
    apply discrepancy_le_of_forall_sum_sq_le_one
    intro j
    fin_cases j <;> norm_num [halfMatrix, Fin.sum_univ_two]
  obtain ⟨χ, hχ, hbd⟩ := discrepancy_le_iff.1 h
  exact ⟨χ, hχ, (colouringDiscrepancy_le_iff (by norm_num)).1 hbd⟩

example : MatrixDiscrepancy.komlosConstant ≤ 36 := MatrixDiscrepancy.komlosConstant_le_thirtySix

example : MatrixDiscrepancy.komlosConstant < ⊤ := MatrixDiscrepancy.komlosConstant_lt_top

example : MatrixDiscrepancy.UniformRectangularBound := MatrixDiscrepancy.uniformRectangularBound

/-- The linear Beck–Fiala bound applies to the three lines of a triangle, each of which has two
points, with every point on two lines and two lines meeting in one point. -/
example : ∃ C : ℝ, 0 < C ∧ ∃ ε : Fin 3 → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
    ∀ i : Fin 3, |∑ j ∈ ({i, i + 1} : Finset (Fin 3)), ε j| ≤ C * Real.sqrt 2 := by
  obtain ⟨C, hC, h⟩ := MathlibExt.Combinatorics.LinearBeckFialaWanted.conjecture_holds
  refine ⟨C, hC, ?_⟩
  have := h 3 3 2 (by norm_num) (fun i => {i, i + 1}) (by decide) (by decide) (by decide)
  simpa using this

end MathlibExtTest.KomlosBound
