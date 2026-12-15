/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PMatrixUnivalence

/-! Tests for Gale-Nikaido's Theorem 1 and its corollaries: the identity matrix is a P-matrix
(reused to exercise the theorems), its inverse has positive diagonal entries, and it forces
`x = 0` from `A.mulVec x ≤ 0`, `x ≥ 0`. -/

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.PMatrixUnivalence

private theorem isPMatrix_one : IsPMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro ι' _ _ f hf
  have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix f f = (1 : Matrix ι' ι' ℝ) := by
    ext i j
    by_cases h : i = j
    · simp [h, Matrix.submatrix_apply, Matrix.one_apply]
    · simp [h, Matrix.submatrix_apply, hf.ne h]
  rw [heq]
  simp

/-- The identity's inverse (the identity itself) has positive diagonal entries. -/
example : 0 < (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 := isPMatrix_one.inv_apply_self_pos 0

/-- Theorem 1 applied to the identity: `1.mulVec x ≤ 0` and `x ≥ 0` force `x = 0`. -/
example (x : Fin 2 → ℝ) (hx1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec x ≤ 0) (hx2 : 0 ≤ x) :
    x = 0 :=
  IsPMatrix.eq_zero_of_mulVec_nonpos_of_nonneg 2 1 isPMatrix_one x hx1 hx2

/-- Corollary 2: the identity has a strictly positive vector `x` with `1.mulVec x` also
strictly positive (witnessed directly by `x = 1`). -/
example : ∃ x : Fin 2 → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec x i :=
  isPMatrix_one.exists_pos_mulVec_pos (by norm_num)

end MathlibExtTest.LinearAlgebra.Matrix.PMatrixUnivalence
