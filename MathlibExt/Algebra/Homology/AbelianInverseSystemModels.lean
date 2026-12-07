/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.UnboundedRightDerivedModels
public import MathlibExt.Algebra.Homology.InverseSystemUnboundedDerivedHolim
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Generic inverse-system model existence and the original native localizer

Let C be abelian with enough injectives and exact countable products.
Countable products and their exactness in the actual category ℕᵒᵖ→C are
pointwise, while the existing inverse-tower injective theorem supplies
enough injectives there. Thus the generic unbounded cochain-model theorem
applies to this actual system category.

Its model property and localizer are definitionally the original ones used
by the native unbounded inverse-limit/holim owner. The generic constructed
object, arrow, and common-span data earn that owner's derivability condition
for arbitrary C. The original model engine and localizer remain the same.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.AbelianInverseSystemModels

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

abbrev Sys := ℕᵒᵖ ⥤ C

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (Sys (C := C)) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (Sys (C := C)) where
  ofShape α := by infer_instance
local instance : HasLimitsOfShape ℕᵒᵖ (Sys (C := C)) := AbelianCountable.hasSequentialLimits

/-- This is the actual old system model property, not a new outcome class. -/
theorem property_agrees : InverseSystemUnboundedDerivedHolim.modelProperty (C := C) =
    UnboundedInjectiveModels.property (C := Sys (C := C)) := rfl

theorem localizer_agrees : InverseSystemUnboundedDerivedHolim.modelLocalizer (C := C) =
    UnboundedInjectiveModels.localizer (C := Sys (C := C)) := rfl

/-- The generic native localization theorem fills the original arbitrary
coefficient category seam for this literal inverse-system localizer. -/
theorem model_isLocalizedEquivalence :
    (InverseSystemUnboundedDerivedHolim.modelLocalizer (C := C)).IsLocalizedEquivalence := by
  change (UnboundedInjectiveModels.localizer (C := Sys (C := C))).IsLocalizedEquivalence
  exact UnboundedInjectiveModelLocalization.isLocalizedEquivalence

theorem model_isRightDerivabilityStructure :
    (InverseSystemUnboundedDerivedHolim.modelLocalizer (C := C)).IsRightDerivabilityStructure := by
  change (UnboundedInjectiveModels.localizer (C := Sys (C := C))).IsRightDerivabilityStructure
  exact UnboundedInjectiveModelLocalization.isRightDerivabilityStructure

/-- The actual original native Guitart square inherits its earned property. -/
theorem canonicalGuitartExact :
    TwoSquare.GuitartExact
      (((InverseSystemUnboundedDerivedHolim.modelLocalizer (C := C)).catCommSq
        ((InverseSystemUnboundedDerivedHolim.W (C := C)).inverseImage
          (InverseSystemUnboundedDerivedHolim.modelInclusion (C := C))).Q
        (InverseSystemUnboundedDerivedHolim.W (C := C)).Q).iso).hom :=
  (model_isRightDerivabilityStructure (C := C)).guitartExact'

abbrev model (I : CochainComplex (Sys (C := C)) ℤ) := UnboundedInjectiveModels.model I
abbrev unit (I : CochainComplex (Sys (C := C)) ℤ) := UnboundedInjectiveModels.unit I

/-- The generated generic unit and model bind the original replacement
record. All its model and augmentation properties were constructed. -/
def replacement (I : CochainComplex (Sys (C := C)) ℤ) :
    InverseSystemKInjectiveReplacement.Replacement I where
  X := model I
  w := unit I
  injective i := SmartInjectiveModel.model_injective I i
  isKInjective := SmartInjectiveModel.model_isKInjective I
  quasiIso := SmartInjectiveModel.unit_quasiIso I

abbrev rightResolution (I : CochainComplex (Sys (C := C)) ℤ) :
    (InverseSystemUnboundedDerivedHolim.modelLocalizer (C := C)).RightResolution I :=
  UnboundedInjectiveModels.rightResolution I

abbrev arrowRightResolution {I J : CochainComplex (Sys (C := C)) ℤ} (f : I ⟶ J) :
    (InverseSystemUnboundedDerivedHolim.modelLocalizer (C := C)).arrow.RightResolution (Arrow.mk f) :=
  UnboundedInjectiveModels.arrowRightResolution f

abbrev domination (I : CochainComplex (Sys (C := C)) ℤ)
    (r : (InverseSystemUnboundedDerivedHolim.modelLocalizer (C := C)).RightResolution I) :
    rightResolution I ⟶ r := UnboundedInjectiveModels.domination I r

end CochainComplex.AbelianInverseSystemModels
