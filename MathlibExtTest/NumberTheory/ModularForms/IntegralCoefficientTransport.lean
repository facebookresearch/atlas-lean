/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.IntegralCoefficientTransport

open MetaMathlibExt.IntegralModelWeightOne

-- Complex conjugation commutes with multiplication by integers.
example (c : ℂ) (m : ℤ) :
    (starRingEnd ℂ).toAddMonoidHom (c * m) = (starRingEnd ℂ).toAddMonoidHom c * m :=
  map_mul_intCast _ c m

-- The coefficients of the complex conjugate of a form of weight `1` on `Γ₁(23)`, under the
-- integral structure, are the conjugates of its coefficients.
example (h : ModularForm.HasIntegralStructureGamma1 23 1) (ε : DirichletCharacter ℂ 23)
    (f : ModularForm (CongruenceSubgroup.Gamma1 23) 1) (hf : ModularForm.HasNebentypus ε f)
    (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ 23 → ∀ n, ModularFormClass.qCoeff f (p * n) +
      ε (p : ZMod 23) * (p : ℂ) ^ ((1 : ℤ) - 1) *
        (if p ∣ n then ModularFormClass.qCoeff f (n / p) else 0) =
        a p * ModularFormClass.qCoeff f n) :
    ∃ g : ModularForm (CongruenceSubgroup.Gamma1 23) 1,
      ∀ n, ModularFormClass.qCoeff g n = starRingEnd ℂ (ModularFormClass.qCoeff f n) := by
  obtain ⟨g, hg, -⟩ := exists_ringHom_conjugate_eigenform h (starRingEnd ℂ) hf ha
  exact ⟨g, hg⟩
