/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialDerivedAdjointComparison
public import MathlibExt.Algebra.Homology.UnboundedRightDerivedShifts

/-!
# Native integer shifts of sequential derived adjoint transport

The original native derived units give the canonical integer-shift
structures on Rlim and the derived coefficient functors. The actual cochain
composition and coefficient-limit comparisons commute with shifts, so both
original composed units commute with shifts.

Their earned native unit factor makes the actual Rlim coefficient comparison
shift compatible by native right-derived uniqueness. This retains all
original shift and coefficient maps, without an input output shift
isomorphism or assumed shift-compatibility square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialDerivedAdjointShifts

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance
local instance : CountableAB4Star (ℕᵒᵖ ⥤ D) where
  ofShape J := by infer_instance
local instance : PreservesFiniteLimits (SequentialAdjointModelData.constant (C := C)) :=
  SequentialAdjointModelData.constant_preservesFiniteLimits
local instance : PreservesFiniteColimits (SequentialAdjointModelData.constant (C := C)) :=
  SequentialAdjointModelData.constant_preservesFiniteColimits

abbrev RlimC := SequentialDerivedAdjointComparison.RlimC (C := C)
abbrev RlimD := SequentialDerivedAdjointComparison.RlimD (D := D)
abbrev RF := SequentialDerivedAdjointComparison.RF (F := F)
abbrev RsysF := SequentialDerivedAdjointComparison.RsysF (F := F)

local instance RlimC_shift : (RlimC (C := C)).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _ (AbelianInverseSystemDerivedLimit.unitNat (C := C))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) ℤ
local instance RlimD_shift : (RlimD (D := D)).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _ (AbelianInverseSystemDerivedLimit.unitNat (C := D))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ D)) ℤ
local instance RF_shift : (RF (F := F)).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _ (UnboundedRightDerived.unitNat F)
    (UnboundedInjectiveModels.W (C := C)) ℤ
local instance RsysF_shift : (RsysF (F := F)).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift _
    (UnboundedRightDerived.unitNat (SequentialDerivedAdjointComparison.sysF (F := F)))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) ℤ

local instance unitRlimC_shift : NatTrans.CommShift (AbelianInverseSystemDerivedLimit.unitNat (C := C)) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift _ (AbelianInverseSystemDerivedLimit.unitNat (C := C))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) ℤ
local instance unitRlimD_shift : NatTrans.CommShift (AbelianInverseSystemDerivedLimit.unitNat (C := D)) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift _ (AbelianInverseSystemDerivedLimit.unitNat (C := D))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ D)) ℤ
local instance unitRF_shift : NatTrans.CommShift (UnboundedRightDerived.unitNat F) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift _ (UnboundedRightDerived.unitNat F)
    (UnboundedInjectiveModels.W (C := C)) ℤ
local instance unitRsysF_shift :
    NatTrans.CommShift (UnboundedRightDerived.unitNat (SequentialDerivedAdjointComparison.sysF (F := F))) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift _
    (UnboundedRightDerived.unitNat (SequentialDerivedAdjointComparison.sysF (F := F)))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) ℤ

local instance leftUnit_shift : NatTrans.CommShift (SequentialDerivedAdjointComparison.leftUnit (F := F)) ℤ := by
  dsimp only [SequentialDerivedAdjointComparison.leftUnit, UnboundedRightDerivedComposition.unitNat]
  infer_instance
local instance rightUnit_shift : NatTrans.CommShift (SequentialDerivedAdjointComparison.rightUnit (F := F)) ℤ := by
  dsimp only [SequentialDerivedAdjointComparison.rightUnit, UnboundedRightDerivedComposition.unitNat]
  infer_instance

local instance left_isRightDerived :
    (RlimC (C := C) ⋙ RF (F := F)).IsRightDerivedFunctor
      (SequentialDerivedAdjointComparison.leftUnit (F := F))
      (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) := by
  change (UnboundedRightDerivedComposition.compound
    (SequentialDerivedAdjointComparison.limC (C := C)) F).IsRightDerivedFunctor _ _
  exact AdjointDerivedComposition.compound_isRightDerived
    (SequentialAdjointModelData.limitAdjunction (C := C)) F

theorem comparison_commShift : NatTrans.CommShift (SequentialDerivedAdjointComparison.comparison adj).hom ℤ := by
  haveI : NatTrans.CommShift (SequentialDerivedAdjointComparison.strictCoefficientIso adj).hom ℤ := by
    dsimp only [SequentialDerivedAdjointComparison.strictCoefficientIso,
      SequentialDerivedAdjointComparison.cochainCoefficientIso]
    infer_instance
  exact NatTrans.CommShift.of_isRightDerivedFunctor
    (SequentialDerivedAdjointComparison.leftUnit (F := F))
    (SequentialDerivedAdjointComparison.rightUnit (F := F))
    (SequentialDerivedAdjointComparison.strictCoefficientIso adj).hom
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) (SequentialDerivedAdjointComparison.unit_factor adj)

@[reassoc]
theorem comparison_shift (X : DerivedCategory (ℕᵒᵖ ⥤ C)) (n : ℤ) :
    ((RlimC (C := C) ⋙ RF (F := F)).commShiftIso n).hom.app X ≫
        ((SequentialDerivedAdjointComparison.comparison adj).hom.app X)⟦n⟧' =
      (SequentialDerivedAdjointComparison.comparison adj).hom.app (X⟦n⟧) ≫
        ((RsysF (F := F) ⋙ RlimD (D := D)).commShiftIso n).hom.app X := by
  haveI := comparison_commShift adj
  exact NatTrans.shift_app_comm (SequentialDerivedAdjointComparison.comparison adj).hom n X

end CochainComplex.SequentialDerivedAdjointShifts
