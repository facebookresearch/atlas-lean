/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.CholeskyBackwardError
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

open Cslib.Algorithms.Lean.FloatingPoint Cslib.Algorithms.Lean.FloatingPoint.LUBackwardError
  Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError

namespace CSLibExtTest.Algorithms.Lean.Numerical.CholeskyBackwardErrorTests

private theorem fl_one : fl 53 (1 : ℝ) = 1 :=
  fl_eq_self (by norm_num) ⟨1, 0, by norm_num, by norm_num⟩

private theorem fl_two : fl 53 (2 : ℝ) = 2 :=
  fl_eq_self (by norm_num) ⟨1, 1, by norm_num, by norm_num⟩

private theorem fl_four : fl 53 (4 : ℝ) = 4 :=
  fl_eq_self (by norm_num) ⟨1, 2, by norm_num, by norm_num⟩

private theorem fl_neg_three : fl 53 (-3 : ℝ) = -3 :=
  fl_eq_self (by norm_num) ⟨-3, 0, by norm_num, by norm_num⟩

private theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- In double precision, Cholesky factorization of the positive definite matrix
`!![4, 2; 2, 5]` computes the factor `!![2, 1; 0, 2]` exactly, with the pivots `4` and `4`: every
intermediate value is a floating-point number. -/
example : IsFlCholesky 53 !![(4 : ℝ), 2; 2, 5] !![(2 : ℝ), 1; 0, 2] where
  isUpperTriangular i j h := by
    fin_cases i <;> fin_cases j <;> simp_all
  pivot_pos j := by
    fin_cases j
    · simp [subDotFl]
    · norm_num [subDotFl, colSeq, fl_one, fl_four]
  diag_eq j := by
    fin_cases j
    · simp [subDotFl, sqrt_four, fl_two]
    · norm_num [subDotFl, colSeq, fl_one, fl_four, sqrt_four, fl_two]
  apply_eq_of_lt i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [subDotFl, fl_one]

/-- In double precision, Cholesky factorization breaks down on the indefinite matrix
`!![1, 2; 2, 1]`: the factor would start with `1` and `2`, and the second pivot is
`fl(1 - fl(2 · 2)) = -3`. -/
example : ¬ ∃ R : Matrix (Fin 2) (Fin 2) ℝ, IsFlCholesky 53 !![(1 : ℝ), 2; 2, 1] R := by
  rintro ⟨R, hR⟩
  have h00 : R 0 0 = 1 := by
    simpa [subDotFl, fl_one] using hR.diag_eq 0
  have h01 : R 0 1 = 2 := by
    simpa [subDotFl, h00, fl_two] using hR.apply_eq_of_lt 0 1 (by decide)
  have hpiv := hR.pivot_pos 1
  norm_num [subDotFl, colSeq, h01, fl_four, fl_neg_three] at hpiv

end CSLibExtTest.Algorithms.Lean.Numerical.CholeskyBackwardErrorTests
