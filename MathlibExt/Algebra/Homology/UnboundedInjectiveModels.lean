/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AbelianCountableLimits
public import MathlibExt.Algebra.Homology.SmartInjectiveModelMaps
public import Mathlib.CategoryTheory.Localization.Resolution

/-!
# Actual unbounded cochain-model data in an arbitrary abelian category

An abelian category with enough injectives and exact countable products has
the sequential limits needed by the constructed smart-truncation model.
The actual model units are mono quasi-isomorphisms into termwise injective
K-injective complexes. This file packages those existing values into a
generic native cochain-model inclusion and its actual object and arrow
right resolutions.

Native injective correction gives literal augmentation maps into every
existing model resolution. The resulting common spans make the native
right-resolution categories connected. No desired model-existence class is
an input, and the product-cone model engine is reused.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.UnboundedInjectiveModels

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits

abbrev W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
def property : ObjectProperty (CochainComplex C ℤ) :=
  fun J => J.IsKInjective ∧ ∀ i : ℤ, Injective (J.X i)
abbrev Models := (property (C := C)).FullSubcategory
abbrev inclusion : Models (C := C) ⥤ CochainComplex C ℤ := (property (C := C)).ι
abbrev modelW := (W (C := C)).inverseImage (inclusion (C := C))

instance model_isKInjective (J : Models (C := C)) : J.obj.IsKInjective := J.property.1
instance model_injective (J : Models (C := C)) (i : ℤ) : Injective (J.obj.X i) := J.property.2 i

def localizer : LocalizerMorphism (modelW (C := C)) (W (C := C)) where
  functor := inclusion (C := C)
  map := by rfl

abbrev model (I : CochainComplex C ℤ) := SmartInjectiveModel.model I
abbrev unit (I : CochainComplex C ℤ) := SmartInjectiveModel.unit I

local instance unit_quasiIso (I : CochainComplex C ℤ) : QuasiIso (unit I) := SmartInjectiveModel.unit_quasiIso I
local instance unit_mono (I : CochainComplex C ℤ) : Mono (unit I) := SmartInjectiveModel.unit_mono I

def object (I : CochainComplex C ℤ) : Models (C := C) :=
  ⟨model I, ⟨SmartInjectiveModel.model_isKInjective I, fun i => SmartInjectiveModel.model_injective I i⟩⟩

/-- The actual model unit in the native generic right-resolution record. -/
def rightResolution (I : CochainComplex C ℤ) : (localizer (C := C)).RightResolution I where
  X₁ := object I
  w := unit I
  hw := SmartInjectiveModel.unit_quasiIso I

/-- The generic cochain model map has the actual literal unit square. -/
def arrowRightResolution {I J : CochainComplex C ℤ} (f : I ⟶ J) :
    (localizer (C := C)).arrow.RightResolution (Arrow.mk f) where
  X₁ := Arrow.mk (ObjectProperty.homMk (SmartInjectiveModelMaps.map f) : object I ⟶ object J)
  w := Arrow.homMk (unit I) (unit J) (SmartInjectiveModelMaps.map_comm f).symm
  hw := ⟨SmartInjectiveModel.unit_quasiIso I, SmartInjectiveModel.unit_quasiIso J⟩

theorem nonempty_rightResolution (I : CochainComplex C ℤ) :
    Nonempty ((localizer (C := C)).RightResolution I) := ⟨rightResolution I⟩

theorem nonempty_arrowRightResolution {I J : CochainComplex C ℤ} (f : I ⟶ J) :
    Nonempty ((localizer (C := C)).arrow.RightResolution (Arrow.mk f)) := ⟨arrowRightResolution f⟩

/-- The earned mono unit and native degree extensions give a literal map
into each other actual model resolution. -/
def domination (I : CochainComplex C ℤ) (r : (localizer (C := C)).RightResolution I) :
    rightResolution I ⟶ r where
  f := ObjectProperty.homMk ((KInjectiveMonoLift.exists_lift (unit I) r.w).choose)
  comm := (KInjectiveMonoLift.exists_lift (unit I) r.w).choose_spec

theorem rightResolution_isConnected (I : CochainComplex C ℤ) :
    IsConnected ((localizer (C := C)).RightResolution I) := by
  haveI := nonempty_rightResolution I
  exact zigzag_isConnected (fun r s =>
    (Zigzag.of_inv (domination I r)).trans (Zigzag.of_hom (domination I s)))

end CochainComplex.UnboundedInjectiveModels
