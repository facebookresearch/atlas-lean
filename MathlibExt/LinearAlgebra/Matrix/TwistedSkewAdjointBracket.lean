/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

/-!
# Twisted brackets of skew-adjoint matrices

Let `D` be a square matrix, `X, Y` `D`-skew-adjoint (`D X + Xᵀ D = 0`) and `S` `D`-self-adjoint
(`D S = Sᵀ D`). Then the twisted bracket `X S Y - Y S X` is again `D`-skew-adjoint. For `S = 1`
this is the closure of `D`-skew-adjoint matrices under the commutator
(`Matrix.isSkewAdjoint_bracket`).
-/

@[expose] public section

open Matrix

namespace Matrix

/-- For `D`-skew-adjoint `X, Y` and `D`-self-adjoint `S`, the twisted bracket `X S Y - Y S X` is
`D`-skew-adjoint. -/
theorem mul_add_transpose_mul_eq_zero_of_twisted_bracket {n : ℕ}
    (D S X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : D * X + Xᵀ * D = 0)
    (hY : D * Y + Yᵀ * D = 0)
    (hS : D * S = Sᵀ * D) :
    D * (X * S * Y - Y * S * X) + (X * S * Y - Y * S * X)ᵀ * D = 0 := by
  have hX1 : Xᵀ * D = -(D * X) := eq_neg_of_add_eq_zero_right hX
  have hY1 : Yᵀ * D = -(D * Y) := eq_neg_of_add_eq_zero_right hY
  have hS' : Sᵀ * D = D * S := hS.symm
  have goal_expand : D * (X * S * Y - Y * S * X) + (X * S * Y - Y * S * X)ᵀ * D
      = D * (X * S * Y) - D * (Y * S * X) + ((X * S * Y)ᵀ * D - (Y * S * X)ᵀ * D) := by
    rw [mul_sub, transpose_sub, sub_mul]
  rw [goal_expand]
  have htXSY : (X * S * Y)ᵀ = Yᵀ * Sᵀ * Xᵀ := by
    rw [transpose_mul, transpose_mul, Matrix.mul_assoc]
  have htYSX : (Y * S * X)ᵀ = Xᵀ * Sᵀ * Yᵀ := by
    rw [transpose_mul, transpose_mul, Matrix.mul_assoc]
  rw [htXSY, htYSX]
  have key1 : Yᵀ * Sᵀ * Xᵀ * D = D * Y * S * X := by
    calc Yᵀ * Sᵀ * Xᵀ * D
        = Yᵀ * Sᵀ * (Xᵀ * D) := by rw [Matrix.mul_assoc (Yᵀ * Sᵀ)]
      _ = Yᵀ * Sᵀ * (-(D * X)) := by rw [hX1]
      _ = -(Yᵀ * Sᵀ * (D * X)) := by rw [mul_neg]
      _ = -(Yᵀ * (Sᵀ * (D * X))) := by rw [Matrix.mul_assoc]
      _ = -(Yᵀ * (Sᵀ * D * X)) := by rw [Matrix.mul_assoc Sᵀ D X]
      _ = -(Yᵀ * (D * S * X)) := by rw [hS']
      _ = -(Yᵀ * D * (S * X)) := by rw [← Matrix.mul_assoc Yᵀ (D * S) X,
                                          ← Matrix.mul_assoc Yᵀ D S,
                                          Matrix.mul_assoc (Yᵀ * D) S X]
      _ = -(-(D * Y) * (S * X)) := by rw [hY1]
      _ = D * Y * (S * X) := by simp only [neg_mul]; exact neg_neg _
      _ = D * Y * S * X := by rw [← Matrix.mul_assoc (D * Y) S X]
  have key2 : Xᵀ * Sᵀ * Yᵀ * D = D * X * S * Y := by
    calc Xᵀ * Sᵀ * Yᵀ * D
        = Xᵀ * Sᵀ * (Yᵀ * D) := by rw [Matrix.mul_assoc (Xᵀ * Sᵀ)]
      _ = Xᵀ * Sᵀ * (-(D * Y)) := by rw [hY1]
      _ = -(Xᵀ * Sᵀ * (D * Y)) := by rw [mul_neg]
      _ = -(Xᵀ * (Sᵀ * (D * Y))) := by rw [Matrix.mul_assoc]
      _ = -(Xᵀ * (Sᵀ * D * Y)) := by rw [Matrix.mul_assoc Sᵀ D Y]
      _ = -(Xᵀ * (D * S * Y)) := by rw [hS']
      _ = -(Xᵀ * D * (S * Y)) := by rw [← Matrix.mul_assoc Xᵀ (D * S) Y,
                                          ← Matrix.mul_assoc Xᵀ D S,
                                          Matrix.mul_assoc (Xᵀ * D) S Y]
      _ = -(-(D * X) * (S * Y)) := by rw [hX1]
      _ = D * X * (S * Y) := by simp only [neg_mul]; exact neg_neg _
      _ = D * X * S * Y := by rw [← Matrix.mul_assoc (D * X) S Y]
  rw [key1, key2]
  have assoc1 : D * (X * S * Y) = D * X * S * Y := by
    rw [← Matrix.mul_assoc D (X * S) Y, ← Matrix.mul_assoc D X S]
  have assoc2 : D * (Y * S * X) = D * Y * S * X := by
    rw [← Matrix.mul_assoc D (Y * S) X, ← Matrix.mul_assoc D Y S]
  rw [assoc1, assoc2]
  abel

end Matrix
