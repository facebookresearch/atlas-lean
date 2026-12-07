/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ExactLimitDerivedUnitAgreement
public import MathlibExt.Algebra.Homology.UnboundedRightDerivedShifts

/-!
# Native integer shifts of the full exact-coefficient Rlim comparison

The original native unbounded units determine the coefficient and Rlim
shift structures. Exact coefficient localization has its native shift
factor, so right-derived uniqueness makes the original exact coefficient
comparison shift compatible. The two actual composed units inherit these
structures through their original transport factors.

Their earned ordinary-limit unit square then gives shift compatibility
of the fully localized Rlim comparison. No desired shift isomorphism or
comparison-shift square is a mathematical hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ExactLimitDerivedShifts

universe uC vC uD vD uA vA uB vB

section ExactCoefficient

variable {A : Type uA} [Category.{vA} A] [Abelian A] [EnoughInjectives A]
  [HasCountableProducts A] [CountableAB4Star A] [HasDerivedCategory A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory B]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local instance : (UnboundedRightDerived.functor G).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _ (UnboundedRightDerived.unitNat G)
    (UnboundedInjectiveModels.W (C := A)) ℤ
local instance : NatTrans.CommShift (UnboundedRightDerived.unitNat G) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift _ (UnboundedRightDerived.unitNat G)
    (UnboundedInjectiveModels.W (C := A)) ℤ

/-- The actual native exact-functor factor and original derived unit
earn shift compatibility of the existing universal comparison. -/
private theorem exactComparison_commShift :
    NatTrans.CommShift (UnboundedRightDerivedExact.comparison G) ℤ := by
  haveI : NatTrans.CommShift (UnboundedRightDerivedExact.nativeUnit G) ℤ := by
    dsimp only [UnboundedRightDerivedExact.nativeUnit]
    infer_instance
  have h : UnboundedRightDerived.unitNat G ≫
      Functor.whiskerLeft DerivedCategory.Q (UnboundedRightDerivedExact.comparison G) =
    𝟙 (UnboundedRightDerived.strictQ G) ≫ UnboundedRightDerivedExact.nativeUnit G := by
    ext I
    simpa only [NatTrans.comp_app, NatTrans.id_app, Functor.whiskerLeft_app, Category.id_comp] using
      UnboundedRightDerivedExact.unit_comparison G I
  exact NatTrans.CommShift.of_isRightDerivedFunctor (UnboundedRightDerived.unitNat G)
    (UnboundedRightDerivedExact.nativeUnit G) (𝟙 (UnboundedRightDerived.strictQ G))
    (UnboundedInjectiveModels.W (C := A)) h

end ExactCoefficient

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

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

local instance : (AbelianInverseSystemDerivedLimit.derivedLimit (C := C)).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _ (AbelianInverseSystemDerivedLimit.unitNat (C := C))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) ℤ
local instance : (AbelianInverseSystemDerivedLimit.derivedLimit (C := D)).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _ (AbelianInverseSystemDerivedLimit.unitNat (C := D))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ D)) ℤ
local instance : (UnboundedRightDerived.functor F).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _ (UnboundedRightDerived.unitNat F)
    (UnboundedInjectiveModels.W (C := C)) ℤ
local instance : (UnboundedRightDerived.functor (ExactSystemCoefficientUnits.sys F)).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _
    (UnboundedRightDerived.unitNat (ExactSystemCoefficientUnits.sys F))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) ℤ

local instance : NatTrans.CommShift (AbelianInverseSystemDerivedLimit.unitNat (C := C)) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift _ (AbelianInverseSystemDerivedLimit.unitNat (C := C))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) ℤ
local instance : NatTrans.CommShift (AbelianInverseSystemDerivedLimit.unitNat (C := D)) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift _ (AbelianInverseSystemDerivedLimit.unitNat (C := D))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ D)) ℤ
local instance : NatTrans.CommShift (UnboundedRightDerived.unitNat F) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift _ (UnboundedRightDerived.unitNat F)
    (UnboundedInjectiveModels.W (C := C)) ℤ
local instance : NatTrans.CommShift
    (UnboundedRightDerived.unitNat (ExactSystemCoefficientUnits.sys F)) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift _
    (UnboundedRightDerived.unitNat (ExactSystemCoefficientUnits.sys F))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) ℤ

/-- These are the native composition shift structures, made available
to importing triangle and homological-functor clients. -/
def leftCommShift : (UnboundedExactLimitCoefficientDescent.left F).CommShift ℤ := inferInstance
def rightCommShift : (UnboundedExactLimitCoefficientDescent.right F).CommShift ℤ := inferInstance

local instance : (UnboundedExactLimitCoefficientDescent.left F).CommShift ℤ := leftCommShift F
local instance : (UnboundedExactLimitCoefficientDescent.right F).CommShift ℤ := rightCommShift F
local instance : NatTrans.CommShift (UnboundedRightDerivedExact.comparison F) ℤ :=
  exactComparison_commShift F
local instance : NatTrans.CommShift
    (UnboundedRightDerivedExact.comparison (ExactSystemCoefficientUnits.sys F)) ℤ :=
  exactComparison_commShift (ExactSystemCoefficientUnits.sys F)

local instance : NatTrans.CommShift (ExactLimitDerivedUnits.leftUnit F) ℤ := by
  dsimp only [ExactLimitDerivedUnits.leftUnit, ExactLimitDerivedUnits.leftTransport,
    ExactLimitNativeDerivedComparison.leftUnit, UnboundedRightDerivedComposition.unitNat]
  infer_instance
local instance : NatTrans.CommShift (ExactLimitDerivedUnits.rightUnit F) ℤ := by
  dsimp only [ExactLimitDerivedUnits.rightUnit, ExactLimitDerivedUnits.rightTransport,
    ExactSystemCoefficientUnits.rightUnit, UnboundedRightDerivedComposition.unitNat]
  infer_instance

/-- The original unit square and native uniqueness give the actual
comparison shift equation on every unbounded derived object. -/
theorem comparison_commShift : NatTrans.CommShift (UnboundedExactLimitCoefficientDescent.comparison F) ℤ := by
  haveI := ExactLimitDerivedUnits.left_isRightDerived F
  have h : ExactLimitDerivedUnits.leftUnit F ≫
      Functor.whiskerLeft DerivedCategory.Q (UnboundedExactLimitCoefficientDescent.comparison F) =
    UnboundedRightDerivedNatTrans.strictMap (ExactLimitStrictCoefficientSquare.ordinary F) ≫
      ExactLimitDerivedUnits.rightUnit F := by
    ext I
    exact ExactLimitDerivedUnitAgreement.unit_factor F I
  exact NatTrans.CommShift.of_isRightDerivedFunctor (ExactLimitDerivedUnits.leftUnit F)
    (ExactLimitDerivedUnits.rightUnit F)
    (UnboundedRightDerivedNatTrans.strictMap (ExactLimitStrictCoefficientSquare.ordinary F))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) h

@[reassoc]
theorem comparison_shift (I : DerivedCategory (ℕᵒᵖ ⥤ C)) (n : ℤ) :
    ((UnboundedExactLimitCoefficientDescent.left F).commShiftIso n).hom.app I ≫
        ((UnboundedExactLimitCoefficientDescent.comparison F).app I)⟦n⟧' =
      (UnboundedExactLimitCoefficientDescent.comparison F).app (I⟦n⟧) ≫
        ((UnboundedExactLimitCoefficientDescent.right F).commShiftIso n).hom.app I := by
  haveI := comparison_commShift F
  exact NatTrans.shift_app_comm (UnboundedExactLimitCoefficientDescent.comparison F) n I

end CochainComplex.ExactLimitDerivedShifts
