/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ModuleSystemDerivedLimit
public import MathlibExtTest.Algebra.Homology.SmartInjectiveUnboundedFinsupp

/-!
# The original unbounded finite-support phantom in actual native Rlim

The original genuinely unbounded 𝔽₂ system complex and its constructed
K-injective model are reused unchanged. The now earned native module-system
derivability structure gives the actual unbounded Rlim functor and unit.
Applying the native unit to the model's nonzero strict-limit H¹ class gives
an actual Rlim H¹ class whose canonical realization is the original native
holim model class.

The actual quasi-isomorphism from the original complex induces an invertible
native Rlim map. Its inverse gives a nonzero Rlim class of the original
unbounded complex, read exactly as the original finite-support phantom.
All actual native stage values remain zero. No outcome isomorphism, missing
factor or global derivability input is supplied in this importing client.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace NativeRlimUnboundedFinsupp

abbrev k := SmartInjectiveUnboundedFinsupp.k
abbrev Sys := ℕᵒᵖ ⥤ ModuleCat.{0} k
abbrev original := SmartInjectiveUnboundedFinsupp.original
abbrev model := SmartInjectiveUnboundedFinsupp.model
abbrev w := SmartInjectiveUnboundedFinsupp.replacement.w

local instance : HasDerivedCategory (ModuleCat.{0} k) := HasDerivedCategory.standard
local instance : HasDerivedCategory Sys := HasDerivedCategory.standard
local instance : model.IsKInjective := SmartInjectiveUnboundedFinsupp.replacement.isKInjective
local instance : QuasiIso w := SmartInjectiveUnboundedFinsupp.replacement.quasiIso

abbrev RF := CochainComplex.ModuleSystemDerivedLimit.derivedLimit k
abbrev H := CochainComplex.ModuleSystemDerivedLimit.homologyFunctor k 1

/-- This is the actual native unit value of the original strict-limit model class. -/
def modelClass : H.obj (RF.obj (DerivedCategory.Q.obj model)) :=
  (H.map (CochainComplex.ModuleSystemDerivedLimit.unit k model)).hom
    ((CochainComplex.ModuleSystemDerivedLimit.strictHomologyIso k model 1).inv.hom
      SmartInjectiveUnboundedFinsupp.strictClass)

/-- Reading the actual native Rlim unit recovers precisely the original native
holim class, using the proved original comparison-unit factor. -/
theorem modelClass_read :
    (CochainComplex.ModuleSystemDerivedLimit.homologyRealization k model 1).hom.hom modelClass =
      SmartInjectiveUnboundedFinsupp.modelClass := by
  change (H.map (CochainComplex.ModuleSystemDerivedLimit.unit k model) ≫
    (CochainComplex.ModuleSystemDerivedLimit.homologyRealization k model 1).hom).hom _ = _
  rw [CochainComplex.ModuleSystemDerivedLimit.unit_homologyRealization,
    ModuleCat.comp_apply, ModuleCat.hom_inv_apply]
  exact SmartInjectiveUnboundedFinsupp.strictClass_read

theorem modelClass_ne_zero : modelClass ≠ 0 := by
  intro h
  exact SmartInjectiveUnboundedFinsupp.modelClass_ne_zero (by rw [← modelClass_read, h, map_zero])

abbrev transition := RF.map (DerivedCategory.Q.map w)

/-- The inverse of the actual native Rlim map of the actual model unit gives
the original unbounded complex's derived-limit cohomology class. -/
def originalClass : H.obj (RF.obj (DerivedCategory.Q.obj original)) :=
  (inv (H.map transition)).hom modelClass

theorem originalClass_toModel : (H.map transition).hom originalClass = modelClass :=
  ModuleCat.hom_inv_apply (asIso (H.map transition)) modelClass

theorem originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  exact modelClass_ne_zero (by rw [← originalClass_toModel, h, map_zero])

/-- The original native Rlim realization retains exactly the original finite-support phantom. -/
theorem originalClass_read :
    (CochainComplex.ModuleSystemDerivedLimit.homologyRealization k original 1).hom.hom originalClass =
      SmartInjectiveUnboundedFinsupp.originalClass := by
  haveI := CochainComplex.InverseSystemHolimPlus.systemHolimMap_quasiIso w
  have hi : Function.Injective (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (CochainComplex.InverseSystemInjectiveModels.towerMap w)) 1).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  change ((CochainComplex.ModuleSystemDerivedLimit.homologyRealization k original 1).hom ≫
    homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (CochainComplex.InverseSystemInjectiveModels.towerMap w)) 1).hom originalClass =
        SmartInjectiveUnboundedFinsupp.modelClass
  rw [← CochainComplex.ModuleSystemDerivedLimit.homologyRealization_naturality k w 1,
    ModuleCat.comp_apply, originalClass_toModel, modelClass_read]

theorem originalClass_stage_zero (n : ℕ) :
    (homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (CochainComplex.InverseSystemInjectiveModels.tower original) n) 1).hom
        ((CochainComplex.ModuleSystemDerivedLimit.homologyRealization k original 1).hom.hom originalClass) =
      0 := by
  rw [originalClass_read]
  exact SmartInjectiveUnboundedFinsupp.originalClass_stage_zero n

example : IsIso (CochainComplex.ModuleSystemDerivedLimit.unit k model) :=
  CochainComplex.ModuleSystemDerivedLimit.unit_isIso_of_isKInjective k model

end NativeRlimUnboundedFinsupp
