/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSetIndex

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Modular

/-- A subgroup has relative index `1` in itself, so the scaling lemma is trivial there. -/
example (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (h : (-1 : SL(2, ℤ)) ∈ Γ) (φ : ℍ → ℂ)
    (hφ : ∀ δ ∈ Γ, ∀ τ, φ (δ • τ) = φ τ) (hint : IntegrableOn φ (gammaFundamentalSet Γ)) :
    ∫ τ in gammaFundamentalSet Γ, φ τ = ∫ τ in gammaFundamentalSet Γ, φ τ := by
  have := setIntegral_gammaFundamentalSet_of_le le_rfl h h hφ hint
  rwa [Subgroup.relIndex_self, one_smul] at this

/-- Conjugation by the identity preserves the index. -/
example (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (h : (-1 : SL(2, ℤ)) ∈ Γ) :
    Γ.index = Γ.index :=
  index_eq_of_conj h h 1 (fun γ hγ => ⟨γ, hγ, by simp⟩) (fun δ hδ => ⟨δ, hδ, by simp⟩)
