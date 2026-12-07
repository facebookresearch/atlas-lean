/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ExactLimitDerivedUnitAgreement
public import MathlibExt.Algebra.Homology.DerivedComposedCoefficientMaps

/-!
# Coefficient naturality on the full unbounded derived system category

An actual natural transformation between exact coefficient functors has
its original native derived transformation. The two original composed
units retain its actual inner and outer coefficient maps. The ordinary
limit.post transformations commute by native limit projections.

Those actual unit factors and earned right-derived uniqueness prove the
coefficient square for the fully localized Rlim comparison. This applies
to arbitrary unbounded derived system objects and their morphisms; no
desired coefficient square or injectivity preservation is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ExactLimitDerivedCoefficientNaturality

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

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
local instance : PreservesFiniteLimits (ExactSystemCoefficientUnits.sys G) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteLimits G
local instance : PreservesFiniteColimits (ExactSystemCoefficientUnits.sys G) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteColimits G

def systemMap (τ : F ⟶ G) : ExactSystemCoefficientUnits.sys F ⟶ ExactSystemCoefficientUnits.sys G :=
  (Functor.whiskeringRight ℕᵒᵖ C D).map τ

def leftMap (τ : F ⟶ G) : UnboundedExactLimitCoefficientDescent.left F ⟶
    UnboundedExactLimitCoefficientDescent.left G :=
  Functor.whiskerLeft (AbelianInverseSystemDerivedLimit.derivedLimit (C := C)) τ.mapDerivedCategory

def rightMap (τ : F ⟶ G) : UnboundedExactLimitCoefficientDescent.right F ⟶
    UnboundedExactLimitCoefficientDescent.right G :=
  Functor.whiskerRight (systemMap τ).mapDerivedCategory
    (AbelianInverseSystemDerivedLimit.derivedLimit (C := D))

@[reassoc]
theorem left_unit_coefficient (τ : F ⟶ G) (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (ExactLimitDerivedUnits.leftUnit F).app I ≫ (leftMap τ).app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map
        (((Functor.whiskerLeft (ExactLimitNativeDerivedComparison.limC (C := C)) τ)
          .mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        (ExactLimitDerivedUnits.leftUnit G).app I := by
  have h := UnboundedRightDerivedExact.coefficient_comparison_app τ
    ((AbelianInverseSystemDerivedLimit.derivedLimit (C := C)).obj (DerivedCategory.Q.obj I))
  dsimp only [ExactLimitDerivedUnits.leftUnit, ExactLimitDerivedUnits.leftTransport,
    leftMap, NatTrans.comp_app, Functor.whiskerLeft_app, isoWhiskerLeft_hom]
  simp only [Category.assoc]
  rw [h, DerivedComposedCoefficientMaps.outer_unit_factor_assoc]

@[reassoc]
theorem right_unit_coefficient (τ : F ⟶ G) (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (ExactLimitDerivedUnits.rightUnit F).app I ≫ (rightMap τ).app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map
        (((Functor.whiskerRight (systemMap τ) (ExactSystemCoefficientUnits.limD (D := D)))
          .mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        (ExactLimitDerivedUnits.rightUnit G).app I := by
  dsimp only [ExactLimitDerivedUnits.rightUnit, ExactLimitDerivedUnits.rightTransport,
    rightMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, isoWhiskerRight_hom]
  simp only [Category.assoc]
  rw [← Functor.map_comp, UnboundedRightDerivedExact.coefficient_comparison_app,
    Functor.map_comp, DerivedComposedCoefficientMaps.inner_unit_factor_assoc]

/-- The original ordinary coefficient square follows from the actual
native projections and the original coefficient transformation. -/
@[reassoc]
theorem ordinary_coefficient_square (τ : F ⟶ G) :
    ExactLimitStrictCoefficientSquare.ordinary F ≫
        Functor.whiskerRight (systemMap τ) (ExactSystemCoefficientUnits.limD (D := D)) =
      Functor.whiskerLeft (ExactLimitNativeDerivedComparison.limC (C := C)) τ ≫
        ExactLimitStrictCoefficientSquare.ordinary G := by
  ext A
  apply limit.hom_ext
  intro n
  change limit.post A F ≫ limMap (Functor.whiskerLeft A τ) ≫ limit.π (A ⋙ G) n =
    τ.app (limit A) ≫ limit.post A G ≫ limit.π (A ⋙ G) n
  rw [limMap_π, ← Category.assoc, limit.post_π, limit.post_π]
  exact τ.naturality (limit.π A n)

@[reassoc]
theorem comparison_coefficient (τ : F ⟶ G) :
    UnboundedExactLimitCoefficientDescent.comparison F ≫ rightMap τ =
      leftMap τ ≫ UnboundedExactLimitCoefficientDescent.comparison G := by
  haveI := ExactLimitDerivedUnits.left_isRightDerived F
  apply (UnboundedExactLimitCoefficientDescent.left F).rightDerived_ext
    (ExactLimitDerivedUnits.leftUnit F) (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C))
    (UnboundedExactLimitCoefficientDescent.right G)
  ext I
  change (ExactLimitDerivedUnits.leftUnit F).app I ≫
      ((UnboundedExactLimitCoefficientDescent.comparison F).app (DerivedCategory.Q.obj I) ≫
        (rightMap τ).app (DerivedCategory.Q.obj I)) =
    (ExactLimitDerivedUnits.leftUnit F).app I ≫
      ((leftMap τ).app (DerivedCategory.Q.obj I) ≫
        (UnboundedExactLimitCoefficientDescent.comparison G).app (DerivedCategory.Q.obj I))
  have hs := congrArg (fun α => (α.mapHomologicalComplex (ComplexShape.up ℤ)).app I)
    (ordinary_coefficient_square τ)
  simp only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] at hs
  rw [ExactLimitDerivedUnitAgreement.unit_factor_assoc, right_unit_coefficient]
  rw [← Functor.map_comp_assoc, hs, Functor.map_comp]
  rw [← ExactLimitDerivedUnitAgreement.unit_factor_assoc,
    ← left_unit_coefficient_assoc]

end CochainComplex.ExactLimitDerivedCoefficientNaturality
