/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ExactLimitNativeDerivedComparison
public import MathlibExt.Algebra.Homology.UnboundedExactLimitCoefficientDescent

/-!
# Original exact-coefficient units for the full unbounded Rlim comparison

The existing exact-functor comparison identifies each native unbounded
coefficient derivation with its original exact localization functor.
Transporting the original composed units by these actual comparisons
gives the units for the full localized coefficient-limit orders.

Their component formulas retain the original native coefficient factors,
strict-limit unit and cochain composition maps. Existing system models
earn their right-derived universal properties. The native derivation of
the ordinary limit.post transformation has exactly these unit factors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ExactLimitDerivedUnits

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
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance
local instance : CountableAB4Star (ℕᵒᵖ ⥤ D) where
  ofShape J := by infer_instance
local instance : PreservesFiniteLimits (ExactSystemCoefficientUnits.sys F) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteLimits F
local instance : PreservesFiniteColimits (ExactSystemCoefficientUnits.sys F) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteColimits F

def leftTransport : ExactLimitNativeDerivedComparison.leftDerived F ≅
    UnboundedExactLimitCoefficientDescent.left F :=
  isoWhiskerLeft (AbelianInverseSystemDerivedLimit.derivedLimit (C := C))
    (UnboundedRightDerivedExact.comparisonIso F)

def rightTransport : ExactSystemCoefficientUnits.rightDerived F ≅
    UnboundedExactLimitCoefficientDescent.right F :=
  isoWhiskerRight (UnboundedRightDerivedExact.comparisonIso (ExactSystemCoefficientUnits.sys F))
    (AbelianInverseSystemDerivedLimit.derivedLimit (C := D))

def leftUnit : UnboundedRightDerived.strictQ (ExactLimitNativeDerivedComparison.leftOrdinary F) ⟶
    DerivedCategory.Q ⋙ UnboundedExactLimitCoefficientDescent.left F :=
  ExactLimitNativeDerivedComparison.leftUnit F ≫ Functor.whiskerLeft DerivedCategory.Q (leftTransport F).hom

def rightUnit : UnboundedRightDerived.strictQ (ExactLimitNativeDerivedComparison.rightOrdinary F) ⟶
    DerivedCategory.Q ⋙ UnboundedExactLimitCoefficientDescent.right F :=
  ExactSystemCoefficientUnits.rightUnit F ≫ Functor.whiskerLeft DerivedCategory.Q (rightTransport F).hom

/-- The original left composed unit has its literal native exact
coefficient factor and original strict-limit unit as its component. -/
theorem leftUnit_app (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (leftUnit F).app I =
      DerivedCategory.Q.map ((UnboundedRightDerivedComposition.cochainComposition
        (ExactLimitNativeDerivedComparison.limC (C := C)) F).inv.app I) ≫
        F.mapDerivedCategoryFactors.inv.app (InverseSystemInjectiveModels.strict I) ≫
        F.mapDerivedCategory.map (AbelianInverseSystemDerivedLimit.unit I) := by
  rw [leftUnit, NatTrans.comp_app, UnboundedRightDerivedComposition.unitNat_app]
  dsimp only [Functor.whiskerLeft_app, leftTransport, isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  simp only [Category.assoc]
  rw [(UnboundedRightDerivedExact.comparison F).naturality]
  rw [UnboundedRightDerivedExact.unit_comparison_assoc]

theorem rightUnit_app (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (rightUnit F).app I =
      DerivedCategory.Q.map ((UnboundedRightDerivedComposition.cochainComposition
        (ExactSystemCoefficientUnits.sys F) (ExactSystemCoefficientUnits.limD (D := D))).inv.app I) ≫
        AbelianInverseSystemDerivedLimit.unit ((AbelianInverseSystemCoefficients.complexes F).obj I) ≫
        (AbelianInverseSystemDerivedLimit.derivedLimit (C := D)).map
          ((ExactSystemCoefficientUnits.sys F).mapDerivedCategoryFactors.inv.app I) := by
  rw [rightUnit, NatTrans.comp_app, UnboundedRightDerivedComposition.unitNat_app]
  dsimp only [Functor.whiskerLeft_app, rightTransport, isoWhiskerRight_hom, Functor.whiskerRight_app]
  simp only [Category.assoc]
  rw [← Functor.map_comp,
    UnboundedRightDerivedExact.unit_comparison]

theorem leftUnit_model_isIso (I : UnboundedInjectiveModels.Models (C := ℕᵒᵖ ⥤ C)) :
    IsIso ((leftUnit F).app I.obj) := by
  haveI := UnboundedRightDerivedComposition.unit_model_isIso
    (ExactLimitNativeDerivedComparison.limC (C := C)) F I
  dsimp only [leftUnit, NatTrans.comp_app, Functor.whiskerLeft_app]
  infer_instance

theorem rightUnit_model_isIso (I : UnboundedInjectiveModels.Models (C := ℕᵒᵖ ⥤ C)) :
    IsIso ((rightUnit F).app I.obj) := by
  haveI := ExactSystemCoefficientUnits.rightUnit_model_isIso F I
  dsimp only [rightUnit, NatTrans.comp_app, Functor.whiskerLeft_app]
  infer_instance

theorem left_isRightDerived : (UnboundedExactLimitCoefficientDescent.left F).IsRightDerivedFunctor
    (leftUnit F) (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) :=
  (UnboundedRightDerived.modelsDerive (ExactLimitNativeDerivedComparison.leftOrdinary F))
    .isRightDerivedFunctor_of_isIso (leftUnit F) (leftUnit_model_isIso F)

theorem right_isRightDerived : (UnboundedExactLimitCoefficientDescent.right F).IsRightDerivedFunctor
    (rightUnit F) (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) :=
  (UnboundedRightDerived.modelsDerive (ExactLimitNativeDerivedComparison.rightOrdinary F))
    .isRightDerivedFunctor_of_isIso (rightUnit F) (rightUnit_model_isIso F)

/-- This is the same native ordinary-limit derived transformation,
transported through the two original exact-functor comparisons. -/
def nativeComparison : UnboundedExactLimitCoefficientDescent.left F ⟶
    UnboundedExactLimitCoefficientDescent.right F :=
  (leftTransport F).inv ≫ ExactLimitNativeDerivedComparison.comparison F ≫ (rightTransport F).hom

@[reassoc]
theorem native_unit_factor (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (leftUnit F).app I ≫ (nativeComparison F).app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map
        (((ExactLimitStrictCoefficientSquare.ordinary F).mapHomologicalComplex
          (ComplexShape.up ℤ)).app I) ≫ (rightUnit F).app I := by
  dsimp only [leftUnit, nativeComparison, rightUnit, NatTrans.comp_app, Functor.whiskerLeft_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [ExactLimitNativeDerivedComparison.unit_factor_assoc]

end CochainComplex.ExactLimitDerivedUnits
