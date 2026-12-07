/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AbelianInverseSystemDerivedLimit
public import MathlibExt.Algebra.Homology.ModuleSystemDerivedLimit
public import MathlibExtTest.Algebra.Homology.NativeRlimUnboundedFinsupp

/-!
# Module systems as clients of the generic abelian existence layer

The generic theorem specializes to the actual module-system category with
native module exact products and enough injectives. The original generated
model, native Rlim unit and all canonical realizations agree with the
previous module values. The original genuinely unbounded 𝔽₂ class therefore
has exactly its original nonzero native Rlim and stage readouts through the
generic API. No source model or native quotient engine is redefined.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace AbelianModuleSystemReception

universe u

variable (R : Type u) [Ring R]

local instance : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ ModuleCat.{u} R) := HasDerivedCategory.standard

/-- Native module hypotheses instantiate the earned arbitrary-abelian
derivability theorem for the very same actual system model localizer. -/
example : (CochainComplex.InverseSystemUnboundedDerivedHolim.modelLocalizer
    (C := ModuleCat.{u} R)).IsRightDerivabilityStructure :=
  CochainComplex.AbelianInverseSystemModels.model_isRightDerivabilityStructure

theorem generated_model_agrees (I : CochainComplex (ℕᵒᵖ ⥤ ModuleCat.{u} R) ℤ) :
    CochainComplex.AbelianInverseSystemModels.model I =
      CochainComplex.InverseSystemSmartKInjectives.model R I := rfl

theorem unit_agrees (I : CochainComplex (ℕᵒᵖ ⥤ ModuleCat.{u} R) ℤ) :
    CochainComplex.AbelianInverseSystemDerivedLimit.unit I =
      CochainComplex.ModuleSystemDerivedLimit.unit R I := rfl

theorem realization_agrees (I : CochainComplex (ℕᵒᵖ ⥤ ModuleCat.{u} R) ℤ) :
    CochainComplex.AbelianInverseSystemDerivedLimit.realization I =
      CochainComplex.ModuleSystemDerivedLimit.realization R I := rfl

theorem homologyRealization_agrees (I : CochainComplex (ℕᵒᵖ ⥤ ModuleCat.{u} R) ℤ) (q : ℤ) :
    CochainComplex.AbelianInverseSystemDerivedLimit.homologyRealization I q =
      CochainComplex.ModuleSystemDerivedLimit.homologyRealization R I q := rfl

end AbelianModuleSystemReception

namespace AbelianModuleSystemReception.Finsupp

abbrev k := NativeRlimUnboundedFinsupp.k
abbrev I := NativeRlimUnboundedFinsupp.original

local instance : HasDerivedCategory (ModuleCat.{0} k) := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ ModuleCat.{0} k) := HasDerivedCategory.standard

example : (CochainComplex.AbelianInverseSystemDerivedLimit.homologyRealization I 1).hom.hom
    NativeRlimUnboundedFinsupp.originalClass = SmartInjectiveUnboundedFinsupp.originalClass :=
  NativeRlimUnboundedFinsupp.originalClass_read

example : NativeRlimUnboundedFinsupp.originalClass ≠ 0 := NativeRlimUnboundedFinsupp.originalClass_ne_zero

example (n : ℕ) :
    (homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (CochainComplex.InverseSystemInjectiveModels.tower I) n) 1).hom
        ((CochainComplex.AbelianInverseSystemDerivedLimit.homologyRealization I 1).hom.hom
          NativeRlimUnboundedFinsupp.originalClass) = 0 :=
  NativeRlimUnboundedFinsupp.originalClass_stage_zero n

end AbelianModuleSystemReception.Finsupp
