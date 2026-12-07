/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ExactSystemCoefficientUnits
public import MathlibExt.Algebra.Homology.ExactLimitStrictCoefficientSquare

/-!
# Native unbounded derivation of the original coefficient-limit map

The original ordinary transformation is limit.post, prolonged to the
actual cochain complexes. Exact outer coefficients give the existing
left composed right-derived unit. On the right, the previously earned
mapped-system unit computations give the right composed derivation.

Their actual native universal comparisons transport the native derived
transformation of limit.post between the two composed derived functors.
Its unit factor is precisely the original prolonged ordinary map. When
countable products are preserved, ordinary limit preservation earns an
isomorphism of this native derived comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ExactLimitNativeDerivedComparison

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

abbrev limC := lim (J := ℕᵒᵖ) (C := C)
abbrev leftOrdinary := InverseSystemDerivedCoefficients.leftFunctor F
abbrev rightOrdinary := InverseSystemDerivedCoefficients.rightFunctor F
abbrev leftDerived := AbelianInverseSystemDerivedLimit.derivedLimit (C := C) ⋙
  UnboundedRightDerived.functor F
abbrev leftUnit := UnboundedRightDerivedComposition.unitNat (limC (C := C)) F

def leftComparisonIso : UnboundedRightDerived.functor (leftOrdinary F) ≅ leftDerived F :=
  UnboundedRightDerivedComposition.comparisonIso (limC (C := C)) F

/-- The middle map is the original native rightDerivedNatTrans of the
ordinary limit.post transformation, with both original native units. -/
def comparison : leftDerived F ⟶ ExactSystemCoefficientUnits.rightDerived F :=
  (leftComparisonIso F).inv ≫
    UnboundedRightDerivedNatTrans.map (ExactLimitStrictCoefficientSquare.ordinary F) ≫
    ExactSystemCoefficientUnits.rightComparison F

@[reassoc]
theorem unit_factor (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (leftUnit F).app I ≫ (comparison F).app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map
        (((ExactLimitStrictCoefficientSquare.ordinary F).mapHomologicalComplex
          (ComplexShape.up ℤ)).app I) ≫ (ExactSystemCoefficientUnits.rightUnit F).app I := by
  have hleft : (leftUnit F).app I ≫ (leftComparisonIso F).inv.app (DerivedCategory.Q.obj I) =
      UnboundedRightDerived.unit (leftOrdinary F) I := by
    apply (cancel_mono (leftComparisonIso F).hom.app (DerivedCategory.Q.obj I)).1
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact (UnboundedRightDerivedComposition.unit_comparison (limC (C := C)) F I).symm
  rw [comparison, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, hleft]
  rw [UnboundedRightDerivedNatTrans.unit_factor_assoc,
    ExactSystemCoefficientUnits.unit_rightComparison]

section Products

variable [∀ (J : Type) [Countable J], PreservesLimitsOfShape (Discrete J) F]

/-- Native sequential-limit preservation fixes the actual ordinary map
as the hom of its earned preservation isomorphism. -/
theorem ordinary_isIso : IsIso (ExactLimitStrictCoefficientSquare.ordinary F) := by
  change IsIso (AbelianInverseSystemCoefficients.limitIso F).hom
  infer_instance

instance comparison_isIso : IsIso (comparison F) := by
  haveI := ordinary_isIso F
  haveI : IsIso (UnboundedRightDerivedNatTrans.map (ExactLimitStrictCoefficientSquare.ordinary F)) := by
    change IsIso (Functor.rightDerivedNatIso
      (UnboundedRightDerived.functor (leftOrdinary F))
      (UnboundedRightDerived.functor (rightOrdinary F))
      (UnboundedRightDerived.unitNat (leftOrdinary F))
      (UnboundedRightDerived.unitNat (rightOrdinary F))
      (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C))
      (asIso (ExactLimitStrictCoefficientSquare.ordinary F))).hom
    infer_instance
  dsimp only [comparison]
  infer_instance

def comparisonIso : leftDerived F ≅ ExactSystemCoefficientUnits.rightDerived F :=
  asIso (comparison F)

end Products

end CochainComplex.ExactLimitNativeDerivedComparison
