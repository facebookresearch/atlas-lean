/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.UnboundedRightDerivedNatTrans

/-!
# Coefficient-natural shifts of the actual unbounded derived functors

The native universal right-derived construction supplies shift structures
from the original cochain shift maps. Its original unit commutes with those
shifts. The actual universal coefficient factor then earns native shift
compatibility of every coefficient natural transformation.

The resulting equation retains the original coefficient map in every
integer degree. Native shift stability of K-injectivity also computes the
same unit on shifted unbounded complexes and generated models, without
choosing an output shift isomorphism as mathematical input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.UnboundedRightDerivedShifts

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits

local instance rfF_shift : (UnboundedRightDerived.functor F).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (UnboundedRightDerived.functor F)
    (UnboundedRightDerived.unitNat F) (UnboundedInjectiveModels.W (C := C)) ℤ
local instance rfG_shift : (UnboundedRightDerived.functor G).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (UnboundedRightDerived.functor G)
    (UnboundedRightDerived.unitNat G) (UnboundedInjectiveModels.W (C := C)) ℤ

local instance unitF_shift : NatTrans.CommShift (UnboundedRightDerived.unitNat F) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift (UnboundedRightDerived.functor F)
    (UnboundedRightDerived.unitNat F) (UnboundedInjectiveModels.W (C := C)) ℤ
local instance unitG_shift : NatTrans.CommShift (UnboundedRightDerived.unitNat G) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift (UnboundedRightDerived.functor G)
    (UnboundedRightDerived.unitNat G) (UnboundedInjectiveModels.W (C := C)) ℤ

/-- Native cochain coefficient maps commute with shifts. The original
universal factor gives the same property for the actual derived map. -/
theorem coefficient_commShift (τ : F ⟶ G) :
    NatTrans.CommShift (UnboundedRightDerivedNatTrans.map τ) ℤ := by
  dsimp only [UnboundedRightDerivedNatTrans.map, UnboundedRightDerivedNatTrans.strictMap]
  infer_instance

@[reassoc]
theorem coefficient_shift (τ : F ⟶ G) (X : DerivedCategory C) (n : ℤ) :
    (UnboundedRightDerived.shiftIso F X n).hom ≫
        ((UnboundedRightDerivedNatTrans.map τ).app X)⟦n⟧' =
      (UnboundedRightDerivedNatTrans.map τ).app (X⟦n⟧) ≫
        (UnboundedRightDerived.shiftIso G X n).hom := by
  haveI := coefficient_commShift τ
  exact NatTrans.shift_app_comm (UnboundedRightDerivedNatTrans.map τ) n X

/-- The same actual native unit computes every shifted K-injective complex. -/
theorem shifted_unit_isIso (F : C ⥤ D) [F.Additive] (I : CochainComplex C ℤ) [I.IsKInjective] (n : ℤ) :
    IsIso (UnboundedRightDerived.unit F (I⟦n⟧)) :=
  UnboundedRightDerived.unit_isIso_of_isKInjective F (I⟦n⟧)

theorem generated_shifted_unit_isIso (F : C ⥤ D) [F.Additive] (I : CochainComplex C ℤ) (n : ℤ) :
    IsIso (UnboundedRightDerived.unit F ((UnboundedInjectiveModels.model I)⟦n⟧)) :=
  shifted_unit_isIso F (UnboundedInjectiveModels.model I) n

end CochainComplex.UnboundedRightDerivedShifts
