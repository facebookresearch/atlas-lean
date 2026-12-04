/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Rotations of ℝ³ have a fixed axis

Every `3 × 3` real orthogonal matrix `R` with determinant `1` has `1` as an eigenvalue:
`det (R - 1) = 0`. From `R (Rᵀ - 1) = 1 - R` and `det R = 1`, `det (R - 1) = det (1 - R)`, which is
`-det (R - 1)` in odd dimension (Euler's rotation theorem).

## Main results

* `Matrix.det_sub_one_eq_zero_of_mul_transpose_eq_one`
-/

@[expose] public section

namespace Matrix

/-- If `R : Matrix (Fin 3) (Fin 3) ℝ` satisfies `R * Rᵀ = 1` and `det R = 1`, then
`det (R - 1) = 0`. -/
theorem det_sub_one_eq_zero_of_mul_transpose_eq_one
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    (horth : R * R.transpose = 1)
    (hdet : R.det = 1) :
    (R - 1).det = 0 := by
  have hmul : R * (R.transpose - 1) = 1 - R := by
    calc
      R * (R.transpose - 1) = R * R.transpose - R * 1 := mul_sub R R.transpose 1
      _ = 1 - R := by rw [horth, mul_one]
  have hdetrel : (R.transpose - 1).det = (1 - R).det := by
    calc
      (R.transpose - 1).det =
          R.det * (R.transpose - 1).det := by rw [hdet, one_mul]
      _ = (R * (R.transpose - 1)).det :=
        (Matrix.det_mul R (R.transpose - 1)).symm
      _ = (1 - R).det := by rw [hmul]
  have hmattrans : (R - 1).transpose = R.transpose - 1 := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  have htrans : (R.transpose - 1).det = (R - 1).det := by
    calc
      (R.transpose - 1).det = ((R - 1).transpose).det := by rw [hmattrans]
      _ = (R - 1).det := Matrix.det_transpose (R - 1)
  have hdetneg (A : Matrix (Fin 3) (Fin 3) ℝ) :
      (-A).det = -A.det := by
    rw [Matrix.det_neg]
    norm_num
  have hneg : (1 - R).det = -(R - 1).det := by
    have heq : (1 - R : Matrix (Fin 3) (Fin 3) ℝ) = -(R - 1) := by
      abel
    calc
      (1 - R).det = (-(R - 1)).det := by rw [heq]
      _ = -(R - 1).det := hdetneg (R - 1)
  rw [htrans, hneg] at hdetrel
  linarith

end Matrix
