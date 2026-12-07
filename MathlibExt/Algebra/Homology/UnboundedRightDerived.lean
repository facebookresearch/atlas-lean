/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.UnboundedInjectiveModelLocalization
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift

/-!
# Native unbounded right-derived functors from generic injective models

Let C be abelian with enough injectives and exact countable products, and let
F : C→D be additive with D abelian. The actual generic cochain-model inclusion
is a native right derivability structure. A weak map between its K-injective
objects is a native homotopy equivalence, and F preserves that homotopy
equivalence. Thus the actual mapped cochain functor followed by native Q
inverts model weak maps and has its native total right-derived functor.

The original native unit computes termwise injective models and every
K-injective complex through the constructed mono-QI replacement. No model
existence or computation isomorphism is a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.UnboundedRightDerived

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : (UnboundedInjectiveModels.localizer (C := C)).IsRightDerivabilityStructure :=
  UnboundedInjectiveModelLocalization.isRightDerivabilityStructure

abbrev strictQ := F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- The actual model weak maps are native homotopy equivalences, so their
coefficient images are quasi-isomorphisms and are inverted by native Q. -/
theorem modelsDerive : (UnboundedInjectiveModels.localizer (C := C)).Derives (strictQ F) := by
  intro I J f hf
  haveI : QuasiIso f.hom := hf
  have he := (CochainComplex.IsKInjective.quasiIso_iff f.hom).mp hf
  haveI : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) :=
    homotopyEquivalences_le_quasiIso D (ComplexShape.up ℤ) _
      (F.homotopyEquivalences_mapHomologicalComplex_map f.hom he)
  exact Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso D (ComplexShape.up ℤ))
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) (by assumption)

instance strictQ_hasPointwiseRightDerived : (strictQ F).HasPointwiseRightDerivedFunctor
    (UnboundedInjectiveModels.W (C := C)) := (modelsDerive F).hasPointwiseRightDerivedFunctor

/-- This is the actual native total right-derived functor. -/
def functor : DerivedCategory C ⥤ DerivedCategory D :=
  (strictQ F).totalRightDerived DerivedCategory.Q (UnboundedInjectiveModels.W (C := C))

abbrev unitNat : strictQ F ⟶ DerivedCategory.Q ⋙ functor F :=
  (strictQ F).totalRightDerivedUnit DerivedCategory.Q (UnboundedInjectiveModels.W (C := C))

abbrev unit (I : CochainComplex C ℤ) := (unitNat F).app I

instance isRightDerived : (functor F).IsRightDerivedFunctor (unitNat F)
    (UnboundedInjectiveModels.W (C := C)) := by dsimp only [functor, unitNat]; infer_instance

instance model_unit_isIso (I : UnboundedInjectiveModels.Models (C := C)) : IsIso (unit F I.obj) :=
  (modelsDerive F).isIso_of_isRightDerivedFunctor (unitNat F) I

/-- The actual additive coefficient image of the constructed replacement
unit is a quasi-isomorphism on a K-injective source. -/
theorem mapped_model_unit_quasiIso (I : CochainComplex C ℤ) [I.IsKInjective] :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (SmartInjectiveModel.unit I)) := by
  haveI := SmartInjectiveModel.unit_quasiIso I
  have he := (CochainComplex.IsKInjective.quasiIso_iff (SmartInjectiveModel.unit I)).mp
    (SmartInjectiveModel.unit_quasiIso I)
  exact homotopyEquivalences_le_quasiIso D (ComplexShape.up ℤ) _
    (F.homotopyEquivalences_mapHomologicalComplex_map _ he)

/-- Naturality of the actual unit and actual replacement earns computation
on every unbounded K-injective complex, including those with noninjective degrees. -/
theorem unit_isIso_of_isKInjective (I : CochainComplex C ℤ) [I.IsKInjective] : IsIso (unit F I) := by
  haveI := SmartInjectiveModel.unit_quasiIso I
  haveI := mapped_model_unit_quasiIso F I
  haveI : IsIso ((strictQ F).map (SmartInjectiveModel.unit I)) := by
    change IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (SmartInjectiveModel.unit I)))
    infer_instance
  haveI : IsIso (unit F (SmartInjectiveModel.model I)) :=
    model_unit_isIso F (UnboundedInjectiveModels.object I)
  have he := (unitNat F).naturality (SmartInjectiveModel.unit I)
  exact IsIso.of_isIso_fac_right he.symm

def computationIso (I : CochainComplex C ℤ) [I.IsKInjective] :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      (functor F).obj (DerivedCategory.Q.obj I) := by
  haveI := unit_isIso_of_isKInjective F I
  exact asIso (unit F I)

/-- Native universal right derivation earns integer-shift compatibility. -/
local instance : (functor F).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (functor F) (unitNat F)
    (UnboundedInjectiveModels.W (C := C)) ℤ
local instance : NatTrans.CommShift (unitNat F) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift (functor F) (unitNat F)
    (UnboundedInjectiveModels.W (C := C)) ℤ

def shiftIso (X : DerivedCategory C) (n : ℤ) : (functor F).obj (X⟦n⟧) ≅ ((functor F).obj X)⟦n⟧ :=
  ((functor F).commShiftIso n).app X

@[reassoc]
theorem unit_shift (I : CochainComplex C ℤ) (n : ℤ) :
    ((strictQ F).commShiftIso n).hom.app I ≫ (unit F I)⟦n⟧' =
      unit F (I⟦n⟧) ≫ ((DerivedCategory.Q ⋙ functor F).commShiftIso n).hom.app I :=
  NatTrans.shift_app_comm (unitNat F) n I

end CochainComplex.UnboundedRightDerived
