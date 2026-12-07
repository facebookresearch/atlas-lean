/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ExactLimitDerivedUnits

/-!
# Agreement of the original holim descent and native ordinary derivation

The original public holim coefficient comparison has the literal strict
coefficient-limit augmentation square. Its native Rlim realization then
gives the same original unit factor as the native unbounded derivation of
limit.post. Actual right-derived uniqueness identifies the two maps on
the full unbounded derived category.

The result is earned from original operators, native localization factors
and the existing injective models. No equality of the desired derived
maps, output isomorphism or coefficient K-injectivity is an assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ExactLimitDerivedUnitAgreement

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance
local instance : PreservesFiniteLimits (ExactSystemCoefficientUnits.sys F) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteLimits F
local instance : PreservesFiniteColimits (ExactSystemCoefficientUnits.sys F) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteColimits F

/-- The original public Rlim component retains the actual degreewise
strict coefficient-limit map and the original target Rlim unit. -/
@[reassoc]
theorem source_unit_square (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    F.mapDerivedCategory.map (AbelianInverseSystemDerivedLimit.unit I) ≫
        AbelianInverseSystemCoefficients.derivedMap F I =
      F.mapDerivedCategoryFactors.hom.app (InverseSystemInjectiveModels.strict I) ≫
        DerivedCategory.Q.map (ExactLimitStrictCoefficientSquare.strictMap F I) ≫
        AbelianInverseSystemDerivedLimit.unit ((AbelianInverseSystemCoefficients.complexes F).obj I) := by
  apply (cancel_mono (AbelianInverseSystemDerivedLimit.realization
    ((AbelianInverseSystemCoefficients.complexes F).obj I)).hom).1
  simp only [Category.assoc]
  rw [AbelianInverseSystemCoefficients.unit_derivedMap,
    AbelianInverseSystemDerivedLimit.unit_realization,
    ← Functor.map_comp, ← ExactLimitStrictCoefficientSquare.comparison_coefficient]

/-- Cancellation here is of the original cochain composition isomorphism,
not of a supplied output map. -/
theorem composition_strictMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (UnboundedRightDerivedComposition.cochainComposition
        (ExactLimitNativeDerivedComparison.limC (C := C)) F).inv.app I ≫
        ExactLimitStrictCoefficientSquare.strictMap F I =
      ((ExactLimitStrictCoefficientSquare.ordinary F).mapHomologicalComplex
          (ComplexShape.up ℤ)).app I ≫
        (UnboundedRightDerivedComposition.cochainComposition
          (ExactSystemCoefficientUnits.sys F) (ExactSystemCoefficientUnits.limD (D := D))).inv.app I := by
  simp only [ExactLimitStrictCoefficientSquare.strictMap, Category.assoc, Iso.inv_hom_id_app_assoc]

@[reassoc]
theorem unit_factor (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (ExactLimitDerivedUnits.leftUnit F).app I ≫
        (UnboundedExactLimitCoefficientDescent.comparison F).app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map
        (((ExactLimitStrictCoefficientSquare.ordinary F).mapHomologicalComplex
          (ComplexShape.up ℤ)).app I) ≫ (ExactLimitDerivedUnits.rightUnit F).app I := by
  rw [ExactLimitDerivedUnits.leftUnit_app, UnboundedExactLimitCoefficientDescent.comparison_component,
    ExactLimitDerivedUnits.rightUnit_app]
  simp only [Category.assoc]
  rw [source_unit_square_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp_assoc, composition_strictMap, Functor.map_comp]
  simp only [Category.assoc]

/-- The fully localized original product/cone map is exactly the native
unbounded derived ordinary-limit transformation through its earned units. -/
theorem comparison_agreement : UnboundedExactLimitCoefficientDescent.comparison F =
    ExactLimitDerivedUnits.nativeComparison F := by
  haveI := ExactLimitDerivedUnits.left_isRightDerived F
  apply (UnboundedExactLimitCoefficientDescent.left F).rightDerived_ext
    (ExactLimitDerivedUnits.leftUnit F) (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C))
    (UnboundedExactLimitCoefficientDescent.right F)
  ext I
  exact (unit_factor F I).trans (ExactLimitDerivedUnits.native_unit_factor F I).symm

end CochainComplex.ExactLimitDerivedUnitAgreement
