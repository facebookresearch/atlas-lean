/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AbelianInverseSystemCoefficients
public import MathlibExt.Algebra.Homology.InverseSystemDerivedCoefficients
public import MathlibExt.Algebra.Homology.UnboundedRightDerivedComposition

/-!
# Original unbounded composed units on exact coefficient system models

The actual adjacent sections of injective system degrees remain sections
after additive coefficients. The existing native strict-limit comparison
therefore earns computation by the original Rlim unit on the mapped
complex, even when its coefficient objects are not injective.

For exact coefficients the pointwise coefficient unit is also invertible
on every original complex. The two native units hence earn the unbounded
right-derived property of Rlim after pointwise coefficient derivation on
the existing system models. No coefficient K-injectivity preservation or
desired derived-composition isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ExactSystemCoefficientUnits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)] (F : C ⥤ D) [F.Additive]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance
local instance : CountableAB4Star (ℕᵒᵖ ⥤ D) where
  ofShape J := by infer_instance

abbrev sys := AbelianInverseSystemCoefficients.systems F
abbrev limD := lim (J := ℕᵒᵖ) (C := D)
abbrev rightOrdinary := sys F ⋙ limD (D := D)
abbrev rightDerived := UnboundedRightDerived.functor (sys F) ⋙
  AbelianInverseSystemDerivedLimit.derivedLimit (C := D)
abbrev rightUnit := UnboundedRightDerivedComposition.unitNat (sys F) (limD (D := D))

/-- The original mapped Rlim unit computes through its earned strict
comparison. Injectivity is required only before applying coefficients. -/
theorem mapped_Rlim_unit_isIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    [∀ q : ℤ, Injective (I.X q)] :
    IsIso (AbelianInverseSystemDerivedLimit.unit
      ((AbelianInverseSystemCoefficients.complexes F).obj I)) :=
  (AbelianInverseSystemDerivedLimit.unit_isIso_iff_comparison _).mpr
    (InverseSystemDerivedCoefficients.mapped_comparison_quasiIso F I)

section Exact

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem systems_preservesFiniteLimits : PreservesFiniteLimits (sys F) :=
  preservesFiniteLimits_of_evaluation _ (fun n => by
    change PreservesFiniteLimits (((evaluation ℕᵒᵖ C).obj n) ⋙ F)
    infer_instance)
theorem systems_preservesFiniteColimits : PreservesFiniteColimits (sys F) :=
  preservesFiniteColimits_of_evaluation _ (fun n => by
    change PreservesFiniteColimits (((evaluation ℕᵒᵖ C).obj n) ⋙ F)
    infer_instance)

local instance : PreservesFiniteLimits (sys F) := systems_preservesFiniteLimits F
local instance : PreservesFiniteColimits (sys F) := systems_preservesFiniteColimits F

/-- Both original native units compute an actual unbounded system model;
the coefficient image is not required to be a K-injective model. -/
theorem rightUnit_model_isIso (I : UnboundedInjectiveModels.Models (C := ℕᵒᵖ ⥤ C)) :
    IsIso ((rightUnit F).app I.obj) := by
  haveI := mapped_Rlim_unit_isIso F I.obj
  haveI := UnboundedRightDerivedExact.unit_isIso (sys F) I.obj
  rw [UnboundedRightDerivedComposition.unitNat_app]
  infer_instance

/-- The existing native model derivability theorem earns composition
from the actual mapped-unit computations above. -/
theorem right_isRightDerived : (rightDerived F).IsRightDerivedFunctor (rightUnit F)
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) :=
  (UnboundedRightDerived.modelsDerive (rightOrdinary F)).isRightDerivedFunctor_of_isIso
    (rightUnit F) (rightUnit_model_isIso F)

def rightComparison : UnboundedRightDerived.functor (rightOrdinary F) ⟶ rightDerived F :=
  (UnboundedRightDerived.functor (rightOrdinary F)).rightDerivedDesc
    (UnboundedRightDerived.unitNat (rightOrdinary F))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) (rightDerived F) (rightUnit F)

instance rightComparison_isIso : IsIso (rightComparison F) :=
  ((UnboundedRightDerived.functor (rightOrdinary F)).isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (UnboundedRightDerived.unitNat (rightOrdinary F))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) (rightDerived F) (rightUnit F)).mp
      (right_isRightDerived F)

def rightComparisonIso : UnboundedRightDerived.functor (rightOrdinary F) ≅ rightDerived F :=
  asIso (rightComparison F)

@[reassoc]
theorem unit_rightComparison (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    UnboundedRightDerived.unit (rightOrdinary F) I ≫
        (rightComparison F).app (DerivedCategory.Q.obj I) = (rightUnit F).app I :=
  (UnboundedRightDerived.functor (rightOrdinary F)).rightDerived_fac_app
    (UnboundedRightDerived.unitNat (rightOrdinary F))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) (rightDerived F) (rightUnit F) I

end Exact

end CochainComplex.ExactSystemCoefficientUnits
