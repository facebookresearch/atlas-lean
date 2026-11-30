/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.IntegralModelWeightOne

open MetaMathlibExt.IntegralModelWeightOne

-- A `ℚ(i)`-linear map `ℂ → ℚ(i)` pulls out the factor `i`.
example (K : IntermediateField ℚ ℂ) (lam : ℂ →ₗ[K] K) (r : K) :
    lam ((r : ℂ) * Complex.I) = r * lam Complex.I :=
  map_coe_mul lam r Complex.I

-- Under the integral structure, a nonzero eigenform of weight `1` and type `(1, ε)` on `Γ₀(23)` has
-- a nonzero eigenform with the same eigenvalues and coefficients in the integers of a number field.
example (h : ModularForm.HasIntegralStructureGamma1 23 1) (ε : DirichletCharacter ℂ 23)
    (f : ModularForm (CongruenceSubgroup.Gamma1 23) 1) (hf0 : f ≠ 0)
    (hf : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ 23 → ∀ n, ModularFormClass.qCoeff f (p * n) +
      ε (p : ZMod 23) * (if p ∣ n then ModularFormClass.qCoeff f (n / p) else 0) =
        a p * ModularFormClass.qCoeff f n) :
    ∃ g : ModularForm (CongruenceSubgroup.Gamma1 23) 1, g ≠ 0 ∧ ModularForm.HasNebentypus ε g := by
  obtain ⟨_, _, _, _, _, _, g, -, -, hg0, hg, -⟩ :=
    integralModelWeightOne_of_hasIntegralStructure h hf0 hf a ha
  exact ⟨g, hg0, hg⟩
