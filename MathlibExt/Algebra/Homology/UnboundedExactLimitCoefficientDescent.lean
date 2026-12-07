/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ExactSystemCoefficientUnits
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Native unbounded localization of the original Rlim coefficient map

The existing original system-cochain comparison uses the actual native
Rlim/holim realizations and the original product-cone coefficient map.
Exact pointwise coefficients have their native derived localization
factor. These original factors let native localization descend that same
cochain comparison to all morphisms of the unbounded derived system
category, including roofs and inverses of quasi-isomorphisms.

Preservation of countable products makes the existing source comparison
an isomorphism, and native liftNatIso earns the corresponding full derived
isomorphism. No output equivalence or chosen localized map is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.UnboundedExactLimitCoefficientDescent

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance : PreservesFiniteLimits (ExactSystemCoefficientUnits.sys F) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteLimits F
local instance : PreservesFiniteColimits (ExactSystemCoefficientUnits.sys F) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteColimits F

abbrev left := AbelianInverseSystemDerivedLimit.derivedLimit (C := C) ⋙ F.mapDerivedCategory
abbrev right := (ExactSystemCoefficientUnits.sys F).mapDerivedCategory ⋙
  AbelianInverseSystemDerivedLimit.derivedLimit (C := D)
abbrev leftSource := (DerivedCategory.Q ⋙ AbelianInverseSystemDerivedLimit.derivedLimit (C := C)) ⋙
  F.mapDerivedCategory
abbrev rightSource := AbelianInverseSystemCoefficients.complexes F ⋙ DerivedCategory.Q ⋙
  AbelianInverseSystemDerivedLimit.derivedLimit (C := D)

/-- The source transformation assembles the original public cochain
components, without changing their product/cone map or realization. -/
def sourceMap : leftSource F ⟶ rightSource F where
  app := AbelianInverseSystemCoefficients.derivedMap F
  naturality := AbelianInverseSystemCoefficients.derivedMap_naturality F

def leftFactor : DerivedCategory.Q ⋙ left F ≅ leftSource F :=
  (Functor.associator DerivedCategory.Q
    (AbelianInverseSystemDerivedLimit.derivedLimit (C := C)) F.mapDerivedCategory).symm

def rightFactor : DerivedCategory.Q ⋙ right F ≅ rightSource F :=
  (Functor.associator DerivedCategory.Q (ExactSystemCoefficientUnits.sys F).mapDerivedCategory
    (AbelianInverseSystemDerivedLimit.derivedLimit (C := D))).symm ≪≫
    isoWhiskerRight (ExactSystemCoefficientUnits.sys F).mapDerivedCategoryFactors
      (AbelianInverseSystemDerivedLimit.derivedLimit (C := D)) ≪≫
    Functor.associator (AbelianInverseSystemCoefficients.complexes F) DerivedCategory.Q
      (AbelianInverseSystemDerivedLimit.derivedLimit (C := D))

local instance leftLifting : Localization.Lifting DerivedCategory.Q
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) (leftSource F) (left F) := ⟨leftFactor F⟩
local instance rightLifting : Localization.Lifting DerivedCategory.Q
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) (rightSource F) (right F) := ⟨rightFactor F⟩

/-- Native localization gives the actual comparison on the full
unbounded derived category, with its original source components. -/
def comparison : left F ⟶ right F :=
  Localization.liftNatTrans DerivedCategory.Q (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C))
    (leftSource F) (rightSource F) (left F) (right F) (sourceMap F)

@[reassoc]
theorem comparison_factor (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (comparison F).app (DerivedCategory.Q.obj I) ≫ (rightFactor F).hom.app I =
      (leftFactor F).hom.app I ≫ AbelianInverseSystemCoefficients.derivedMap F I := by
  rw [comparison, Localization.liftNatTrans_app]
  simp only [Localization.Lifting.iso, sourceMap, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

/-- The original native pointwise coefficient factor is the only
additional component after the existing cochain-level comparison. -/
theorem comparison_component (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (comparison F).app (DerivedCategory.Q.obj I) =
      AbelianInverseSystemCoefficients.derivedMap F I ≫
        (AbelianInverseSystemDerivedLimit.derivedLimit (C := D)).map
          ((ExactSystemCoefficientUnits.sys F).mapDerivedCategoryFactors.inv.app I) := by
  rw [comparison, Localization.liftNatTrans_app]
  change 𝟙 _ ≫ AbelianInverseSystemCoefficients.derivedMap F I ≫
      (AbelianInverseSystemDerivedLimit.derivedLimit (C := D)).map
        ((ExactSystemCoefficientUnits.sys F).mapDerivedCategoryFactors.inv.app I) = _
  rw [Category.id_comp]

@[reassoc]
theorem comparison_naturality {I J : DerivedCategory (ℕᵒᵖ ⥤ C)} (a : I ⟶ J) :
    (left F).map a ≫ (comparison F).app J = (comparison F).app I ≫ (right F).map a :=
  (comparison F).naturality a

section Products

variable [∀ (J : Type) [Countable J], PreservesLimitsOfShape (Discrete J) F]

/-- The native lift of the already earned source isomorphism has the
same original map as its hom, so all unbounded components are invertible. -/
instance comparison_isIso : IsIso (comparison F) := by
  change IsIso (Localization.liftNatIso DerivedCategory.Q
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C))
    (leftSource F) (rightSource F) (left F) (right F)
    (AbelianInverseSystemCoefficients.derivedNatIso F)).hom
  infer_instance

def comparisonIso : left F ≅ right F := asIso (comparison F)

end Products

end CochainComplex.UnboundedExactLimitCoefficientDescent
