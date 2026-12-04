/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCocycleProduct
public import MathlibExt.CategoryTheory.Abelian.Ext.SizeEquiv

/-!
# Carrier transport of the computed quotient product

Reuse the existing additive `Ext.sizeEquiv` and identify its actual map with native
`Ext.chgUniv`. A class computed in the same supplied injective resolution has the same
native derived morphism in both carrier universes. Consequently the independently
constructed quotient product gives compatible Ext products in those universes.

The raw quotient remains in the Hom universe `v`; the two Ext universes and the chosen
derived-category universe are independent. No morphisms between resolution complexes
are assumed small in an Ext carrier universe.
-/

@[expose] public section

noncomputable section

open CategoryTheory CochainComplex HomComplex

universe u v wD w₁ w₂

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasExt.{w₁} C] [HasExt.{w₂} C] [HasDerivedCategory.{wD} C]

namespace Abelian.Ext

/-- The existing additive size comparison is the native universe-change map. This is
an interoperability equality of actual maps through the same chosen derived category. -/
theorem sizeEquiv_apply_eq_chgUniv {X Y : C} {n : ℕ} (α : Ext.{w₁} X Y n) :
    sizeEquiv.{wD, w₁, w₂, v, u} X Y n α = Ext.chgUniv.{w₂} α := by
  apply Ext.ext
  rw [sizeEquiv_hom]
  exact (Ext.homEquiv_chgUniv α).symm

end Abelian.Ext

namespace InjectiveResolution

variable {X Y Z : C}

/-- The same native quotient class in a supplied injective resolution represents the
same Ext class under existing size transport. Only singleton-to-resolution Ext charts
occur here; no small chart on an arbitrary intermediate resolution is introduced. -/
theorem extEquivCohomologyClass_symm_sizeEquiv (I : InjectiveResolution Y) {n : ℕ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex n) :
    Abelian.Ext.sizeEquiv.{wD, w₁, w₂, v, u} X Y n
        ((I.extEquivCohomologyClass.{w₁, v, u}).symm σ) =
      (I.extEquivCohomologyClass.{w₂, v, u}).symm σ := by
  obtain ⟨x, rfl⟩ := CohomologyClass.mk_surjective σ
  apply Abelian.Ext.ext
  rw [Abelian.Ext.sizeEquiv_hom, I.extEquivCohomologyClass_symm_mk_hom,
    I.extEquivCohomologyClass_symm_mk_hom]

/-- Comparing the independently constructed quotient product with Ext commutes with
changing its carrier universe. The actual supplied resolution and raw class are unchanged. -/
theorem cohomologyClassProduct_sizeEquiv (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℕ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    Abelian.Ext.sizeEquiv.{wD, w₁, w₂, v, u} X Z c
        ((IZ.extEquivCohomologyClass.{w₁, v, u}).symm
          (cohomologyClassProduct IY IZ σ τ (show (a : ℤ) + b = c by omega))) =
      ((IY.extEquivCohomologyClass.{w₂, v, u}).symm σ).comp
        ((IZ.extEquivCohomologyClass.{w₂, v, u}).symm τ) h := by
  rw [extEquivCohomologyClass_symm_sizeEquiv, cohomologyClassProduct_ext]

/-- The computed product gives the same comparison through native `chgUniv`, with
both carrier worlds retained. -/
theorem cohomologyClassProduct_chgUniv (IY : InjectiveResolution Y)
    (IZ : InjectiveResolution Z) {a b c : ℕ}
    (σ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) IY.cochainComplex a)
    (τ : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Y) IZ.cochainComplex b)
    (h : a + b = c) :
    Abelian.Ext.chgUniv.{w₂}
        ((IZ.extEquivCohomologyClass.{w₁, v, u}).symm
          (cohomologyClassProduct IY IZ σ τ (show (a : ℤ) + b = c by omega))) =
      ((IY.extEquivCohomologyClass.{w₂, v, u}).symm σ).comp
        ((IZ.extEquivCohomologyClass.{w₂, v, u}).symm τ) h := by
  rw [← Abelian.Ext.sizeEquiv_apply_eq_chgUniv]
  exact cohomologyClassProduct_sizeEquiv IY IZ σ τ h

end InjectiveResolution
end CategoryTheory
