/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Topology.Compactification.OnePoint.ThreePointReduction

/-! Tests for `MathlibExt.Topology.Compactification.OnePoint.ThreePointReduction`. -/

open OnePoint

namespace MathlibExtTest.ThreePointReduction

-- The general statement.
example (T : Finset (OnePoint ℚ)) :
    ∃ q, IsThreePointComposite q ∧ ∀ t ∈ T,
      q t = ((0 : ℚ) : OnePoint ℚ) ∨ q t = ((1 : ℚ) : OnePoint ℚ) ∨ q t = ∞ :=
  exists_isThreePointComposite_image_subset T

-- `q₁` for `m = n = 1` is `4 z (1 - z)`: it sends `1 / 2` to `1`.
example : belyiPolynomialMap 1 1 ((1 / 2 : ℚ) : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) := by
  have h := Polynomial.belyiPolynomial_eval_div 1 1 one_pos one_pos
  norm_num at h
  rw [belyiPolynomialMap, map_some, h]

-- Composites are closed under composition.
example {f g : OnePoint ℚ → OnePoint ℚ} (hf : IsThreePointComposite f)
    (hg : IsThreePointComposite g) : IsThreePointComposite (f ∘ g) :=
  .comp hf hg

end MathlibExtTest.ThreePointReduction
