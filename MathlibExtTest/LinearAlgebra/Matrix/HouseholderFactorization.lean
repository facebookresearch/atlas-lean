/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HouseholderFactorization
import MathlibExt.LinearAlgebra.Matrix.HouseholderUpdateCost
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for rank-independent Householder QR -/

open Matrix MathlibExt.LinearAlgebra.Matrix.QR

-- Empty matrices, one row, the square last pivot, and the tall last pivot.
example : householderUpdateCost 0 0 = 0 ∧ householderUpdateCost 4 0 = 0 ∧
    householderUpdateCost 1 1 = 0 ∧ householderUpdateCost 2 2 = 16 ∧
    householderUpdateCost 3 2 = 32 := by decide

-- With no rows or columns, the elimination product and the reconstruction product are empty.
example (A : Matrix (Fin 0) (Fin 0) ℝ) :
    ∃ us : List (Fin 0 → ℝ), us = [] ∧ A = (us.map householderMatrix).prod * A := by
  obtain ⟨us, hl, _⟩ := exists_householder_qr A (by decide)
  have hempty : us = [] := List.length_eq_zero_iff.mp hl
  exact ⟨us, hempty, by simp [hempty]⟩

-- Even an identity step needs a pivot row. A first column alone does not suffice.
example (A : Matrix (Fin 0) (Fin 1) ℝ) : ¬ IsHouseholderRun 0 A [0] := by
  simp [IsHouseholderRun]

-- Two dependent columns: the first is not yet triangular, and the second vanishes below
-- the diagonal after reducing the first. The identity step still has a slot in the run.
private def dependent : Matrix (Fin 3) (Fin 2) ℝ := !![7, 14; -24, -48; 0, 0]
private noncomputable def normal₁ : Fin 3 → ℝ := ![3/5, 4/5, 0]
private noncomputable def normal₂ : Fin 3 → ℝ := ![0, 3/5, 4/5]

private theorem first_update : householderMatrix normal₁ * dependent = !![25, 50; 0, 0; 0, 0] := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [householderMatrix, normal₁, dependent, Fin.sum_univ_succ, vecMulVec_apply,
      Matrix.one_apply]

-- A witness with exactly two list entries, including the zero normal.
example : IsHouseholderRun 0 dependent [normal₁, 0] := by
  have hu : ‖WithLp.toLp 2 normal₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [normal₁, Fin.sum_univ_succ]
  refine ⟨Or.inr hu, by simp, by simp, ⟨0, 0, rfl, rfl, ?_⟩, ?_⟩
  · intro i _
    rw [first_update]
    fin_cases i <;> norm_num
  · rw [first_update]
    refine ⟨Or.inl rfl, by simp, by simp, ⟨1, 1, rfl, rfl, ?_⟩, trivial⟩
    intro i hi
    fin_cases i <;> norm_num at *

-- Reversing the order really changes the reduction, even for unit normals with the correct
-- trailing supports. The entry in the third row detects the reversal.
example : (householderMatrix normal₂ * householderMatrix normal₁) 2 0 ≠
    (householderMatrix normal₁ * householderMatrix normal₂) 2 0 := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  norm_num [householderMatrix, normal₁, normal₂, Fin.sum_univ_succ, vecMulVec_apply,
    Matrix.one_apply]

#print axioms MathlibExt.LinearAlgebra.Matrix.QR.exists_householder_qr
#print axioms MathlibExt.LinearAlgebra.Matrix.QR.three_mul_householderUpdateCost
