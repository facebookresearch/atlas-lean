/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.IntegralModelWeightOne

open MetaMathlibExt.IntegralModelWeightOne

-- Under the integral structure, a nonzero eigenform of weight `1` and type `(1, ε)` on `Γ₀(23)` has
-- an integral model `g`, coefficients `σ(b n)` with `b n` integers of a number field `K`, whose
-- conjugate by any embedding `τ` of `K` has coefficients `τ(b n)`; for `τ = σ` it is `g`.
example (h : ModularForm.HasIntegralStructureGamma1 23 1) (ε : DirichletCharacter ℂ 23)
    (f : ModularForm (CongruenceSubgroup.Gamma1 23) 1) (hf0 : f ≠ 0)
    (hf : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ 23 → ∀ n, ModularFormClass.qCoeff f (p * n) +
      ε (p : ZMod 23) * (if p ∣ n then ModularFormClass.qCoeff f (n / p) else 0) =
        a p * ModularFormClass.qCoeff f n) :
    ∃ (g gσ : ModularForm (CongruenceSubgroup.Gamma1 23) 1), g ≠ 0 ∧
      ∀ n, ModularFormClass.qCoeff gσ n = ModularFormClass.qCoeff g n := by
  obtain ⟨_, _, _, σK, _, _, b, g, -, -, hg0, -, -, hb, -, hτ⟩ :=
    integralModelWeightOne_of_hasIntegralStructure h hf0 hf a ha
  obtain ⟨-, gσ, -, hgσ, -⟩ := hτ σK
  exact ⟨g, gσ, hg0, fun n => (hgσ n).trans (hb n)⟩
