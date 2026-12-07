/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SmartKInjectiveHomotopyModels
public import MathlibExt.Algebra.Homology.InverseSystemUnboundedDerivedHolim
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Actual unbounded K-injective model data for inverse systems of modules

The category is the actual inverse-system category ℕᵒᵖ⥤ModuleCat R. Native
module AB4Star and pointwise exact limits earn its countable exact products;
the existing inverse-tower injective theorem supplies enough injectives.
The smart-truncation product-cone model therefore supplies an actual
termwise injective K-injective complex and a mono quasi-isomorphism for every
unbounded system complex.

These values bind the existing actual unbounded cochain-model localizer:
object right resolutions, literal arrow right resolutions, and common spans
of right resolutions are constructed. The native global derivability-structure
instance is left separate; these are its actual model and coherence data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.InverseSystemSmartKInjectives

universe u

variable (R : Type u) [Ring R]

abbrev Sys := ℕᵒᵖ ⥤ ModuleCat.{u} R

local instance : EnoughInjectives (Sys R) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

/-- Exact countable products are earned pointwise from native module AB4Star. -/
local instance : CountableAB4Star (Sys R) where
  ofShape α := by infer_instance

local instance : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard
local instance : HasDerivedCategory (Sys R) := HasDerivedCategory.standard

abbrev model (I : CochainComplex (Sys R) ℤ) := SmartInjectiveModel.model I
abbrev unit (I : CochainComplex (Sys R) ℤ) := SmartInjectiveModel.unit I

local instance unit_quasiIso (I : CochainComplex (Sys R) ℤ) : QuasiIso (unit R I) :=
  SmartInjectiveModel.unit_quasiIso I
local instance unit_mono (I : CochainComplex (Sys R) ℤ) : Mono (unit R I) := SmartInjectiveModel.unit_mono I

/-- The original unbounded replacement record receives these earned model values. -/
def replacement (I : CochainComplex (Sys R) ℤ) : InverseSystemKInjectiveReplacement.Replacement I where
  X := model R I
  w := unit R I
  injective i := SmartInjectiveModel.model_injective I i
  isKInjective := SmartInjectiveModel.model_isKInjective I
  quasiIso := SmartInjectiveModel.unit_quasiIso I

/-- The actual model object in the existing native cochain-model localizer. -/
def object (I : CochainComplex (Sys R) ℤ) :
    InverseSystemUnboundedDerivedHolim.Models (C := ModuleCat.{u} R) :=
  ⟨model R I, ⟨SmartInjectiveModel.model_isKInjective I, fun i => SmartInjectiveModel.model_injective I i⟩⟩

def rightResolution (I : CochainComplex (Sys R) ℤ) :
    (InverseSystemUnboundedDerivedHolim.modelLocalizer (C := ModuleCat.{u} R)).RightResolution I where
  X₁ := object R I
  w := unit R I
  hw := SmartInjectiveModel.unit_quasiIso I

/-- Each arrow has a literal augmentation square, using the corrected native
model lift rather than a merely homotopy-commuting square. -/
def arrowRightResolution {I J : CochainComplex (Sys R) ℤ} (f : I ⟶ J) :
    (InverseSystemUnboundedDerivedHolim.modelLocalizer
      (C := ModuleCat.{u} R)).arrow.RightResolution (Arrow.mk f) where
  X₁ := Arrow.mk (ObjectProperty.homMk (SmartInjectiveModelMaps.map f) : object R I ⟶ object R J)
  w := Arrow.homMk (unit R I) (unit R J) (SmartInjectiveModelMaps.map_comm f).symm
  hw := ⟨SmartInjectiveModel.unit_quasiIso I, SmartInjectiveModel.unit_quasiIso J⟩

/-- Actual object model existence, without registering a global derivability instance. -/
theorem nonempty_rightResolution (I : CochainComplex (Sys R) ℤ) :
    Nonempty ((InverseSystemUnboundedDerivedHolim.modelLocalizer (C := ModuleCat.{u} R)).RightResolution I) :=
  ⟨rightResolution R I⟩

theorem nonempty_arrowRightResolution {I J : CochainComplex (Sys R) ℤ} (f : I ⟶ J) :
    Nonempty ((InverseSystemUnboundedDerivedHolim.modelLocalizer
      (C := ModuleCat.{u} R)).arrow.RightResolution (Arrow.mk f)) :=
  ⟨arrowRightResolution R f⟩

/-- The actual mono unit lifts literally into any existing native model resolution. -/
def domination (I : CochainComplex (Sys R) ℤ)
    (r : (InverseSystemUnboundedDerivedHolim.modelLocalizer (C := ModuleCat.{u} R)).RightResolution I) :
    rightResolution R I ⟶ r where
  f := ObjectProperty.homMk ((KInjectiveMonoLift.exists_lift (unit R I) r.w).choose)
  comm := (KInjectiveMonoLift.exists_lift (unit R I) r.w).choose_spec

/-- These literal model maps give an actual common-span zigzag between any
two native right resolutions of the same system complex. -/
theorem rightResolution_isConnected (I : CochainComplex (Sys R) ℤ) :
    IsConnected ((InverseSystemUnboundedDerivedHolim.modelLocalizer
      (C := ModuleCat.{u} R)).RightResolution I) := by
  haveI := nonempty_rightResolution R I
  exact zigzag_isConnected (fun r s =>
    (Zigzag.of_inv (domination R I r)).trans (Zigzag.of_hom (domination R I s)))

end CochainComplex.InverseSystemSmartKInjectives
