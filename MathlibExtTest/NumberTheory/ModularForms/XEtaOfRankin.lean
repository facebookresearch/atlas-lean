/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.XEtaOfRankin

open CongruenceSubgroup ModularFormClass MetaMathlibExt MetaMathlibExt.DeligneSerre41

-- Rankin's bound and the integral model give the sets `X_η`.
example (hR : IrreducibilityWeightOne.Rankin511) (hInt : IntegralModelWeightOne) : XEta :=
  xEta_of_rankin hR hInt

-- Specialized to one weight-one cuspidal eigenform and `η = 1/2`.
example (hR : IrreducibilityWeightOne.Rankin511) (hInt : IntegralModelWeightOne) (N : ℕ)
    [NeZero N] (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) 1)
    (hcusp : ∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) (hf : f ≠ 0)
    (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) :
    ∃ X : Set ℕ, UniformBoundModL.UpperDensityLE X (1 / 2) ∧
      ∃ Y : Finset ℂ, ∀ p : ℕ, p.Prime → ¬p ∣ N → p ∉ X → a p ∈ Y :=
  xEta_of_rankin hR hInt N ε f hcusp hf hfε a ha (1 / 2) (by norm_num)

-- The integral model supplies, for one coefficient function `b`, the model `g` with
-- `q`-coefficients `σK (b n)` and each conjugate `gτ` with `q`-coefficients `τ (b n)`.
example (hInt : IntegralModelWeightOne) (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N)
    (f : ModularForm (Gamma1 N) 1) (hf : f ≠ 0) (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σK : K →+* ℂ)
      (b : ℕ → NumberField.RingOfIntegers K) (g : ModularForm (Gamma1 N) 1),
      (∀ n, σK (b n) = qCoeff g n) ∧
        ∀ τ : K →+* ℂ, ∃ gτ : ModularForm (Gamma1 N) 1, ∀ n, qCoeff gτ n = τ (b n) := by
  obtain ⟨K, _, _, σK, _a', _e', b, g, -, -, -, -, -, hgb, -, hconj⟩ := hInt N ε f hf hfε a ha
  refine ⟨K, inferInstance, inferInstance, σK, b, g, hgb, fun τ ↦ ?_⟩
  obtain ⟨-, gτ, -, hgτb, -⟩ := hconj τ
  exact ⟨gτ, hgτb⟩
