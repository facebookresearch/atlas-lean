/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.GenusZeroRationalPlace

/-!
# Tests for the nonconstant function with one simple pole in genus zero
-/

set_option autoImplicit false

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

-- The nonconstant function is in particular nonzero.
example [IsCurveOver K F] (hC : ConstantsAreBase K F)
    (hRR : ∃ W : Divisor K F, ∀ D : Divisor K F,
      (ell D : ℤ) - (ell (W - D) : ℤ) = Divisor.degree D + 1 - (genusFF K F : ℤ))
    (hg : genusFF K F = 0) {P : Place K F} (hP : P.deg = 1) :
    ∃ x ∈ LSpace (Finsupp.single P 1 : Divisor K F), x ≠ 0 := by
  obtain ⟨x, hx, hne⟩ := exists_mem_lSpace_single_not_mem_range hC hRR hg hP
  exact ⟨x, hx, fun h => hne ⟨0, by rw [h, map_zero]⟩⟩

end AlgebraicCurve
