/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Tests for eigenvalues of triangular matrices and the triangular Hurwitz test.

Rational `2 × 2` triangular matrices with diagonal entries `2, -3` and off-diagonal entry `5`
check that the diagonal entries are eigenvalues and that the off-diagonal entry is not. Real
`2 × 2` triangular matrices with a positive off-diagonal entry `4` check the Hurwitz test: it
holds for the diagonal `-1, -2`, and fails for the diagonals `-1, 3` and `-1, 0`. -/

@[expose] public section

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.TriangularHurwitz

/-- A lower-triangular rational matrix with diagonal `2, -3` and off-diagonal entry `5`. -/
def lowerQ : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 5, -3]

/-- An upper-triangular rational matrix with diagonal `2, -3` and off-diagonal entry `5`. -/
def upperQ : Matrix (Fin 2) (Fin 2) ℚ := !![2, 5; 0, -3]

theorem lowerQ_isLowerTriangular : lowerQ.IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
  fin_cases i <;> fin_cases j <;> simp_all [lowerQ]

theorem upperQ_isUpperTriangular : upperQ.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [upperQ]

example : (2 : ℚ) ∈ spectrum ℚ lowerQ := lowerQ_isLowerTriangular.mem_spectrum_iff.2 ⟨0, rfl⟩

example : (-3 : ℚ) ∈ spectrum ℚ lowerQ := lowerQ_isLowerTriangular.mem_spectrum_iff.2 ⟨1, rfl⟩

/-- The off-diagonal entry `5` is not an eigenvalue. -/
example : (5 : ℚ) ∉ spectrum ℚ lowerQ := by
  rw [lowerQ_isLowerTriangular.mem_spectrum_iff]
  rintro ⟨i, hi⟩
  fin_cases i <;> norm_num [lowerQ] at hi

example : (2 : ℚ) ∈ spectrum ℚ upperQ := upperQ_isUpperTriangular.mem_spectrum_iff.2 ⟨0, rfl⟩

example : (-3 : ℚ) ∈ spectrum ℚ upperQ := upperQ_isUpperTriangular.mem_spectrum_iff.2 ⟨1, rfl⟩

/-- The off-diagonal entry `5` is not an eigenvalue. -/
example : (5 : ℚ) ∉ spectrum ℚ upperQ := by
  rw [upperQ_isUpperTriangular.mem_spectrum_iff]
  rintro ⟨i, hi⟩
  fin_cases i <;> norm_num [upperQ] at hi

/-- A lower-triangular real matrix with diagonal `a, b` and off-diagonal entry `4`. -/
noncomputable def lowerR (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 4, b]

/-- An upper-triangular real matrix with diagonal `a, b` and off-diagonal entry `4`. -/
noncomputable def upperR (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, 4; 0, b]

theorem lowerR_isLowerTriangular (a b : ℝ) : (lowerR a b).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
  fin_cases i <;> fin_cases j <;> simp_all [lowerR]

theorem upperR_isUpperTriangular (a b : ℝ) : (upperR a b).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [upperR]

/-- Negative diagonal: Hurwitz, although the off-diagonal entry is positive. -/
example : (lowerR (-1) (-2)).IsHurwitz := by
  rw [(lowerR_isLowerTriangular _ _).isHurwitz_iff, Fin.forall_fin_two]
  norm_num [lowerR]

/-- A positive diagonal entry: not Hurwitz. -/
example : ¬ (lowerR (-1) 3).IsHurwitz := by
  rw [(lowerR_isLowerTriangular _ _).isHurwitz_iff, Fin.forall_fin_two]
  norm_num [lowerR]

/-- A zero diagonal entry: not Hurwitz. -/
example : ¬ (lowerR (-1) 0).IsHurwitz := by
  rw [(lowerR_isLowerTriangular _ _).isHurwitz_iff, Fin.forall_fin_two]
  norm_num [lowerR]

/-- Negative diagonal: Hurwitz, although the off-diagonal entry is positive. -/
example : (upperR (-1) (-2)).IsHurwitz := by
  rw [(upperR_isUpperTriangular _ _).isHurwitz_iff, Fin.forall_fin_two]
  norm_num [upperR]

/-- A positive diagonal entry: not Hurwitz. -/
example : ¬ (upperR (-1) 3).IsHurwitz := by
  rw [(upperR_isUpperTriangular _ _).isHurwitz_iff, Fin.forall_fin_two]
  norm_num [upperR]

/-- A zero diagonal entry: not Hurwitz. -/
example : ¬ (upperR (-1) 0).IsHurwitz := by
  rw [(upperR_isUpperTriangular _ _).isHurwitz_iff, Fin.forall_fin_two]
  norm_num [upperR]

end MathlibExtTest.LinearAlgebra.Matrix.TriangularHurwitz
