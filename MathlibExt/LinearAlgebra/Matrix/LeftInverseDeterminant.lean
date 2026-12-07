/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Determinants detect a missing left inverse

For a matrix `A` over a field, every product `X * A` has determinant zero
exactly when `A` has no left inverse. The nontrivial direction uses a product
with nonzero determinant to build the left inverse `(B * A)⁻¹ * B`.
-/

@[expose] public section

namespace Matrix

variable {F ι κ : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Over a field `F`, every left multiple of `A` is singular if and only if `A` has no left
inverse. -/
theorem forall_det_mul_eq_zero_iff_not_exists_mul_eq_one (A : Matrix κ ι F) :
    (∀ X : Matrix ι κ F, (X * A).det = 0) ↔ ¬ ∃ B : Matrix ι κ F, B * A = 1 := by
  constructor
  · intro h hleft
    obtain ⟨B, hB⟩ := hleft
    have hzero : (1 : F) = 0 := by
      simpa [hB] using h B
    exact one_ne_zero hzero
  · intro h B
    by_contra hdet
    apply h
    refine ⟨(B * A)⁻¹ * B, ?_⟩
    have hu : IsUnit (B * A).det := isUnit_iff_ne_zero.mpr hdet
    have hinv : (B * A)⁻¹ * (B * A) = 1 := nonsing_inv_mul _ hu
    simpa only [Matrix.mul_assoc] using hinv

end Matrix
