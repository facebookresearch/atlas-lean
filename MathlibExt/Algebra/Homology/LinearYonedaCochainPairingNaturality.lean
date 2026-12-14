/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.LinearYonedaCochainPairing

/-!
# Input-diagram naturality of linear Yoneda cochain pairings

The existing pairing follows the specified chain diagonal and coefficient map.
Precomposing that diagonal gives the original Hom-complex map. A commuting
diagram of diagonals gives the corresponding two-input cochain pairing square.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite

universe v u

namespace HomologicalComplex

variable (R : Type v) [CommRing R]
variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
variable {K₁ K₂ K₃ : ChainComplex C ℕ} {M N P : C} [HasTensor K₁ K₂]

/-- Precomposing the chain diagonal retains the canonical cochain pairing. -/
theorem linearYonedaCochainPair_comp {L₃ : ChainComplex C ℕ}
    (Δ : K₃ ⟶ tensorObj K₁ K₂) (f₃ : L₃ ⟶ K₃)
    (μ : M ⊗ N ⟶ P) (p q : ℕ) :
    linearYonedaCochainPair R C Δ μ p q ≫
        ((linearHomCochainComplexFunctor R C P).map f₃.op).f (p + q) =
      linearYonedaCochainPair R C (f₃ ≫ Δ) μ p q := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro φ ψ
  change f₃.f (p + q) ≫ (Δ.f (p + q) ≫
      linearYonedaPairingDesc C μ p q φ ψ) =
    (f₃ ≫ Δ).f (p + q) ≫ linearYonedaPairingDesc C μ p q φ ψ
  simp only [HomologicalComplex.comp_f, Category.assoc]

/-- The existing graded cochain pairing preserves diagonal precomposition. -/
theorem linearYonedaCochainGradedPairing_pair_comp {L₃ : ChainComplex C ℕ}
    (Δ : K₃ ⟶ tensorObj K₁ K₂) (f₃ : L₃ ⟶ K₃)
    (μ : M ⊗ N ⟶ P) (p q : ℕ) :
    (linearYonedaCochainGradedPairing R C Δ μ).pair p q ≫
        ((linearHomCochainComplexFunctor R C P).map f₃.op).f (p + q) =
      (linearYonedaCochainGradedPairing R C (f₃ ≫ Δ) μ).pair p q := by
  rw [linearYonedaCochainGradedPairing_pair, linearYonedaCochainGradedPairing_pair]
  exact linearYonedaCochainPair_comp R C Δ f₃ μ p q

/-- A commuting diagonal diagram gives the canonical two-input cochain square. -/
theorem linearYonedaCochainPair_naturality
    {L₁ L₂ L₃ : ChainComplex C ℕ} [HasTensor L₁ L₂]
    (ΔK : K₃ ⟶ tensorObj K₁ K₂) (ΔL : L₃ ⟶ tensorObj L₁ L₂)
    (f₁ : L₁ ⟶ K₁) (f₂ : L₂ ⟶ K₂) (f₃ : L₃ ⟶ K₃)
    (hΔ : f₃ ≫ ΔK = ΔL ≫ tensorHom f₁ f₂)
    (μ : M ⊗ N ⟶ P) (p q : ℕ) :
    linearYonedaCochainPair R C ΔK μ p q ≫
        ((linearHomCochainComplexFunctor R C P).map f₃.op).f (p + q) =
      (((linearHomCochainComplexFunctor R C M).map f₁.op).f p ⊗ₘ
        ((linearHomCochainComplexFunctor R C N).map f₂.op).f q) ≫
          linearYonedaCochainPair R C ΔL μ p q := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro φ ψ
  change f₃.f (p + q) ≫ ΔK.f (p + q) ≫ linearYonedaPairingDesc C μ p q φ ψ =
    ΔL.f (p + q) ≫ linearYonedaPairingDesc C μ p q (f₁.f p ≫ φ) (f₂.f q ≫ ψ)
  have hΔn : f₃.f (p + q) ≫ ΔK.f (p + q) =
      ΔL.f (p + q) ≫ (tensorHom f₁ f₂).f (p + q) := by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun f => f.f (p + q)) hΔ
  rw [← Category.assoc, hΔn, Category.assoc, linearYonedaPairingDesc_naturality C]

/-- The existing graded pairing is natural in a commuting diagram of diagonals. -/
theorem linearYonedaCochainGradedPairing_naturality
    {L₁ L₂ L₃ : ChainComplex C ℕ} [HasTensor L₁ L₂]
    (ΔK : K₃ ⟶ tensorObj K₁ K₂) (ΔL : L₃ ⟶ tensorObj L₁ L₂)
    (f₁ : L₁ ⟶ K₁) (f₂ : L₂ ⟶ K₂) (f₃ : L₃ ⟶ K₃)
    (hΔ : f₃ ≫ ΔK = ΔL ≫ tensorHom f₁ f₂)
    (μ : M ⊗ N ⟶ P) (p q : ℕ) :
    (linearYonedaCochainGradedPairing R C ΔK μ).pair p q ≫
        ((linearHomCochainComplexFunctor R C P).map f₃.op).f (p + q) =
      (((linearHomCochainComplexFunctor R C M).map f₁.op).f p ⊗ₘ
        ((linearHomCochainComplexFunctor R C N).map f₂.op).f q) ≫
          (linearYonedaCochainGradedPairing R C ΔL μ).pair p q := by
  rw [linearYonedaCochainGradedPairing_pair, linearYonedaCochainGradedPairing_pair]
  exact linearYonedaCochainPair_naturality R C ΔK ΔL f₁ f₂ f₃ hΔ μ p q

end HomologicalComplex
