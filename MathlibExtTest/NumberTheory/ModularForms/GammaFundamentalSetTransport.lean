/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSetTransport

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Modular

/-- Conjugation by the identity moves nothing. -/
example (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (h : (-1 : SL(2, ℤ)) ∈ Γ) (φ : ℍ → ℂ)
    (hφ : ∀ δ ∈ Γ, ∀ τ, φ (δ • τ) = φ τ) :
    ∫ τ in gammaFundamentalSet Γ, φ τ = ∫ τ in gammaFundamentalSet Γ, φ ((1 : GL (Fin 2) ℝ) • τ) :=
  setIntegral_gammaFundamentalSet_comp_smul h h 1 (fun γ hγ => ⟨γ, hγ, by simp⟩)
    (fun δ hδ => ⟨δ, hδ, by simp⟩) hφ

/-- The fundamental set of `SL(2, ℤ)` itself is a fundamental domain of the effective quotient. -/
example : IsFundamentalDomain (GammaFundamentalSet.Eff ⊤) (gammaFundamentalSet ⊤) :=
  GammaFundamentalSet.isFundamentalDomain_gammaFundamentalSet (Subgroup.mem_top _)
