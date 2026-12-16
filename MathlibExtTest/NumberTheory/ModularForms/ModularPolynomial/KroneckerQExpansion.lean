/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.KroneckerQExpansion

open ModularCurve Polynomial

/-- `Φ_p(j̄, j̄^p) = 0` over `𝔽_p((q))`. -/
example (p : ℕ) [Fact p.Prime] (data : ModularPolynomialData p) :
    (data.Φ.map (eval₂RingHom (Int.castRingHom _)
      (coeffMap (Int.castRingHom (ZMod p)) jqInt))).eval
      (coeffMap (Int.castRingHom (ZMod p)) jqInt ^ p) = 0 := by
  rw [data.map_eval₂_jqInt_zmod p]
  simp

/-- The integral Laurent expansion of `j` starts with `q⁻¹`. -/
example : jqInt.coeff (-1) = 1 := by
  have h := congrArg (HahnSeries.coeff · (-1)) coeffMap_jqInt
  simp only [coeffMap_coeff, coeff_jq_neg_one] at h
  simpa using h

/-- It maps to the rational Laurent expansion `jq`. -/
example : coeffMap (Int.castRingHom ℚ) jqInt = jq := coeffMap_jqInt
