/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Sylvester's determinant identity and the push-through identity

For rectangular matrices `B : m × n` and `C : n × m` over a field, if `1 - B C` is invertible then so
is `1 - C B`, and `C (1 - B C)⁻¹ = (1 - C B)⁻¹ C`.

## Main declarations

* `Matrix.det_one_sub_mul_comm_ne_zero_and_mul_inv_eq`
-/

@[expose] public section



namespace Matrix

/-- Over a field `F`, if `det (1 - B C) ≠ 0` then `det (1 - C B) ≠ 0` and
`C (1 - B C)⁻¹ = (1 - C B)⁻¹ C`. -/
theorem det_one_sub_mul_comm_ne_zero_and_mul_inv_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {F : Type*} [Field F]
    (B : Matrix m n F) (C : Matrix n m F)
    (h : (1 - B * C).det ≠ 0) :
    (1 - C * B).det ≠ 0 ∧ C * (1 - B * C)⁻¹ = (1 - C * B)⁻¹ * C := by
  have hdet_cb : (1 - C * B).det ≠ 0 := by
    rw [← Matrix.det_one_sub_mul_comm B C]; exact h
  refine ⟨hdet_cb, ?_⟩
  have comm : (1 - C * B) * C = C * (1 - B * C) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have hU_bc : IsUnit (1 - B * C).det := Ne.isUnit h
  have hU_cb : IsUnit (1 - C * B).det := Ne.isUnit hdet_cb
  have lhs_eq : (1 - C * B)⁻¹ * ((1 - C * B) * C) * (1 - B * C)⁻¹ = C * (1 - B * C)⁻¹ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU_cb, Matrix.one_mul]
  have rhs_eq : (1 - C * B)⁻¹ * (C * (1 - B * C)) * (1 - B * C)⁻¹ = (1 - C * B)⁻¹ * C := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU_bc, Matrix.mul_one]
  rw [← lhs_eq, comm, rhs_eq]

end Matrix
