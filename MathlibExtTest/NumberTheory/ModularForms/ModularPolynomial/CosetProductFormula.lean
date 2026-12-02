/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.CosetProductFormula

open ModularCurve UpperHalfPlane Polynomial

/-- Compares coefficient zero on both sides: the constant coefficient of `Φ_ℓ(j(τ), Y)` is that
of the coset product. -/
example (ℓ : ℕ) [Fact ℓ.Prime] (data : ModularPolynomialData ℓ) (τ : ℍ) :
    (data.Φ.map (eval₂RingHom (Int.castRingHom ℂ) (WLight.jFunction τ))).coeff 0 =
      ((X - C (WLight.jFunction (ModularForm.heckeDiagMatrix ℓ • τ))) *
        ∏ b : Fin ℓ, (X - C (WLight.jFunction (ModularForm.heckeUpperMatrix ℓ (b : ℕ) • τ)))).coeff 0 := by
  rw [ModularPolynomialData.map_eval₂_jFunction_eq_prod]

/-- `j(ℓτ)` is a root of `Φ_ℓ(j(τ), Y)`. -/
example (ℓ : ℕ) [Fact ℓ.Prime] (data : ModularPolynomialData ℓ) (τ : ℍ) :
    (data.Φ.map (eval₂RingHom (Int.castRingHom ℂ) (WLight.jFunction τ))).IsRoot
      (WLight.jFunction (ModularForm.heckeDiagMatrix ℓ • τ)) := by
  rw [ModularPolynomialData.map_eval₂_jFunction_eq_prod]
  simp
