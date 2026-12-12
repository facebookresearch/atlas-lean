/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.HasseBoundModularModel

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HasseBoundModularModel`. -/

open WeierstrassCurve

namespace MathlibExtTest.HasseBoundModularModel

-- From the two conjuncts of `IsModularModelOfConductorLevel`, in one line.
example (W : WeierstrassCurve ℤ) {N : ℕ} (hmod : W.IsModularModelOfLevel N)
    (hbad : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ W.Δ → ℓ ∣ N) :
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2, f.IsNormalizedEigenform ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖(UpperHalfPlane.qExpansion 1 f).coeff p‖ ≤ 2 * √p := by
  obtain ⟨f, hfe, hf⟩ := hmod
  exact ⟨f, hfe, CuspForm.norm_qCoeff_le_two_mul_sqrt_of_isModularModel f W hbad hf⟩

-- A modular model of exact conductor level is one of conductor level.
example (W : WeierstrassCurve ℤ) (h : W.IsModularModelOfExactConductorLevel) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
      f.IsNormalizedEigenform ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖(UpperHalfPlane.qExpansion 1 f).coeff p‖ ≤ 2 * √p :=
  h.isModularModelOfConductorLevel.exists_norm_qCoeff_le

-- The bound at one good prime, in the `ModularFormClass.qCoeff` form of the hypothesis.
example {N : ℕ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (W : WeierstrassCurve ℤ) {p : ℕ}
    (hp : p.Prime) (hgood : W.IsGoodPrimeFor p)
    (hap : ModularFormClass.qCoeff f p = (W.apOfModel p (hp := ⟨hp⟩) : ℂ)) :
    ‖(UpperHalfPlane.qExpansion 1 f).coeff p‖ ≤ 2 * √p :=
  CuspForm.norm_qCoeff_le_two_mul_sqrt_of_eq_apOfModel f W hp hgood hap

end MathlibExtTest.HasseBoundModularModel
