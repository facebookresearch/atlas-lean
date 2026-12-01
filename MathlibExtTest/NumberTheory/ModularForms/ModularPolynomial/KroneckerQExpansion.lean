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
