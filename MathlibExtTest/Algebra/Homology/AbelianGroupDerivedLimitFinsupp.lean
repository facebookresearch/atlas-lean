/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AbelianInverseSystemCoefficients
public import MathlibExtTest.Algebra.Homology.SmartInjectiveUnboundedFinsupp
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Native derived inverse limits in abelian groups

The actual forgetful functor from 𝔽₂-modules to abelian groups is additive,
exact, and preserves countable products. The native cone/product coefficient
map and native homology comparison transport the existing constant-e₀
finite-support phantom into actual abelian-group holim cohomology. Its value
at every original stage is zero, while the global class remains nonzero.

The generic abelian-category theorem supplies native Rlim and its unit for
these group systems. A degree-zero original complex has zero strict H¹, so
its original native unit is not invertible. The genuinely unbounded original
complex has a constructed termwise injective K-injective group-system model
and a nonzero actual Rlim class. The group model is constructed in the group
system category; forgetting a module injective is not used to obtain it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace AbelianGroupDerivedLimitFinsupp

abbrev k := SmartInjectiveUnboundedFinsupp.k
abbrev Groups := AddCommGrpCat.{0}
abbrev Sys := ℕᵒᵖ ⥤ Groups
abbrev U : ModuleCat.{0} k ⥤ Groups := forget₂ (ModuleCat.{0} k) Groups
abbrev USys := CochainComplex.AbelianInverseSystemCoefficients.systems U
abbrev UCoh := CochainComplex.AbelianInverseSystemCoefficients.complexes U

local instance : HasDerivedCategory Groups := HasDerivedCategory.standard
local instance : HasDerivedCategory Sys := HasDerivedCategory.standard
local instance : HasDerivedCategory (ModuleCat.{0} k) := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ ModuleCat.{0} k) := HasDerivedCategory.standard
local instance : EnoughInjectives Sys := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star Sys where
  ofShape α := by infer_instance
local instance : HasLimitsOfShape ℕᵒᵖ Sys := AbelianCountable.hasSequentialLimits

abbrev groupA := USys.obj StrictDerivedHolimFinsupp.A
abbrev boundedOriginal := UCoh.obj (StrictDerivedHolimFinsupp.systemComplex StrictDerivedHolimFinsupp.A)
abbrev fullOriginal := UCoh.obj SmartInjectiveUnboundedFinsupp.original

abbrev RF := CochainComplex.AbelianInverseSystemDerivedLimit.derivedLimit (C := Groups)
abbrev H := CochainComplex.AbelianInverseSystemDerivedLimit.homologyFunctor (C := Groups) 1

/-- The comparison is the original native coefficient homology isomorphism
followed by the original actual product/cone comparison. -/
abbrev boundedHolimIso := CochainComplex.AbelianInverseSystemCoefficients.homologyIso U
  (StrictDerivedHolimFinsupp.systemComplex StrictDerivedHolimFinsupp.A) 1

def boundedHolimClass :
    (CochainComplex.sequentialHomotopyLimit
      (CochainComplex.InverseSystemInjectiveModels.tower boundedOriginal)).homology 1 :=
  boundedHolimIso.hom StrictDerivedHolimFinsupp.phantom

theorem boundedHolimClass_ne_zero : boundedHolimClass ≠ 0 := by
  have hi : Function.Injective boundedHolimIso.hom :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  intro h
  exact StrictDerivedHolimFinsupp.phantom_ne_zero
    (hi (by simpa only [boundedHolimClass, map_zero] using h))

/-- The transported class has zero value under every literal native stage map. -/
theorem boundedHolimClass_stage_zero (n : ℕ) :
    (homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (CochainComplex.InverseSystemInjectiveModels.tower boundedOriginal) n) 1) boundedHolimClass = 0 := by
  change (boundedHolimIso.hom ≫ homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (CochainComplex.InverseSystemInjectiveModels.tower boundedOriginal) n) 1)
        StrictDerivedHolimFinsupp.phantom = 0
  rw [CochainComplex.AbelianInverseSystemCoefficients.homologyIso_stage]
  change (HomologicalComplex.NativeCoefficientHomology.iso U
    ((CochainComplex.InverseSystemInjectiveModels.tower
      (StrictDerivedHolimFinsupp.systemComplex StrictDerivedHolimFinsupp.A)).obj (op n)) 1).hom
      ((homologyMap (CochainComplex.SequentialHolimTriangles.stage
        (CochainComplex.InverseSystemInjectiveModels.tower
          (StrictDerivedHolimFinsupp.systemComplex StrictDerivedHolimFinsupp.A)) n) 1).hom
            StrictDerivedHolimFinsupp.phantom) = 0
  rw [StrictDerivedHolimFinsupp.phantom_stage_zero, map_zero]

theorem boundedOriginal_X_one_isZero : IsZero (boundedOriginal.X 1) :=
  USys.map_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 StrictDerivedHolimFinsupp.A 1 (by decide))

theorem boundedStrict_homology_one_isZero :
    IsZero ((CochainComplex.InverseSystemInjectiveModels.strict boundedOriginal).homology 1) :=
  ((CochainComplex.InverseSystemInjectiveModels.strict boundedOriginal).sc 1)
    .isZero_homology_of_isZero_X₂
      ((lim (J := ℕᵒᵖ) (C := Groups)).map_isZero boundedOriginal_X_one_isZero)

/-- This actual group-system comparison cannot recover the nonzero lim¹ class. -/
theorem bounded_comparison_not_quasiIso :
    ¬ QuasiIso (CochainComplex.InverseSystemInjectiveModels.comparison boundedOriginal) := by
  intro h
  haveI := h
  have hf : homologyMap (CochainComplex.InverseSystemInjectiveModels.comparison boundedOriginal) 1 = 0 :=
    boundedStrict_homology_one_isZero.eq_of_src _ 0
  have hz := IsZero.of_epi_eq_zero _ hf
  exact boundedHolimClass_ne_zero
    (congrArg (fun f => f.hom boundedHolimClass) (hz.eq_of_src (𝟙 _) 0))

theorem bounded_native_unit_not_isIso :
    ¬ IsIso (CochainComplex.AbelianInverseSystemDerivedLimit.unit boundedOriginal) := by
  intro h
  exact bounded_comparison_not_quasiIso
    ((CochainComplex.AbelianInverseSystemDerivedLimit.unit_isIso_iff_comparison boundedOriginal).mp h)

def boundedDerivedClass : H.obj (RF.obj (DerivedCategory.Q.obj boundedOriginal)) :=
  (CochainComplex.AbelianInverseSystemDerivedLimit.homologyRealization boundedOriginal 1).inv
    boundedHolimClass

theorem boundedDerivedClass_read :
    (CochainComplex.AbelianInverseSystemDerivedLimit.homologyRealization boundedOriginal 1).hom
      boundedDerivedClass = boundedHolimClass := AddCommGrpCat.hom_inv_apply _ _

theorem boundedDerivedClass_ne_zero : boundedDerivedClass ≠ 0 := by
  intro h
  exact boundedHolimClass_ne_zero (by rw [← boundedDerivedClass_read, h, map_zero])

abbrev fullHolimIso := CochainComplex.AbelianInverseSystemCoefficients.homologyIso U
  SmartInjectiveUnboundedFinsupp.original 1

def fullHolimClass :
    (CochainComplex.sequentialHomotopyLimit
      (CochainComplex.InverseSystemInjectiveModels.tower fullOriginal)).homology 1 :=
  fullHolimIso.hom SmartInjectiveUnboundedFinsupp.originalClass

theorem fullHolimClass_ne_zero : fullHolimClass ≠ 0 := by
  have hi : Function.Injective fullHolimIso.hom :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  intro h
  exact SmartInjectiveUnboundedFinsupp.originalClass_ne_zero
    (hi (by simpa only [fullHolimClass, map_zero] using h))

theorem fullHolimClass_stage_zero (n : ℕ) :
    (homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (CochainComplex.InverseSystemInjectiveModels.tower fullOriginal) n) 1) fullHolimClass = 0 := by
  change (fullHolimIso.hom ≫ homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (CochainComplex.InverseSystemInjectiveModels.tower fullOriginal) n) 1)
        SmartInjectiveUnboundedFinsupp.originalClass = 0
  rw [CochainComplex.AbelianInverseSystemCoefficients.homologyIso_stage]
  change (HomologicalComplex.NativeCoefficientHomology.iso U
    ((CochainComplex.InverseSystemInjectiveModels.tower SmartInjectiveUnboundedFinsupp.original).obj
      (op n)) 1).hom
      ((homologyMap (CochainComplex.SequentialHolimTriangles.stage
        (CochainComplex.InverseSystemInjectiveModels.tower SmartInjectiveUnboundedFinsupp.original) n) 1).hom
          SmartInjectiveUnboundedFinsupp.originalClass) = 0
  rw [SmartInjectiveUnboundedFinsupp.originalClass_stage_zero, map_zero]

theorem groupA_not_isZero : ¬ IsZero groupA := by
  intro h
  apply SmartInjectiveUnboundedFinsupp.A_not_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  apply USys.zero_of_map_zero
  simpa only [Functor.map_id] using (IsZero.iff_id_eq_zero groupA).mp h

/-- This actual group complex is genuinely unbounded in the original
cochain degrees, independently of its constructed group-system model. -/
theorem fullOriginal_not_isStrictlyGE (d : ℤ) : ¬ fullOriginal.IsStrictlyGE d := by
  intro h
  haveI := h
  exact groupA_not_isZero (fullOriginal.isZero_of_isStrictlyGE d (d - 1) (by omega))

abbrev replacement := CochainComplex.AbelianInverseSystemModels.replacement fullOriginal
abbrev groupModel := replacement.X

local instance : groupModel.IsKInjective := replacement.isKInjective
local instance groupModel_injective (q : ℤ) : Injective (groupModel.X q) := replacement.injective q
local instance : QuasiIso replacement.w := replacement.quasiIso

def fullDerivedClass : H.obj (RF.obj (DerivedCategory.Q.obj fullOriginal)) :=
  (CochainComplex.AbelianInverseSystemDerivedLimit.homologyRealization fullOriginal 1).inv fullHolimClass

theorem fullDerivedClass_read :
    (CochainComplex.AbelianInverseSystemDerivedLimit.homologyRealization fullOriginal 1).hom
      fullDerivedClass = fullHolimClass := AddCommGrpCat.hom_inv_apply _ _

theorem fullDerivedClass_ne_zero : fullDerivedClass ≠ 0 := by
  intro h
  exact fullHolimClass_ne_zero (by rw [← fullDerivedClass_read, h, map_zero])

/-- The actual native Rlim map of the constructed group-model unit retains
the nonzero original class; its value does not come from a forgotten module model. -/
def modelDerivedClass : H.obj (RF.obj (DerivedCategory.Q.obj groupModel)) :=
  (H.map (RF.map (DerivedCategory.Q.map replacement.w))) fullDerivedClass

theorem modelDerivedClass_ne_zero : modelDerivedClass ≠ 0 := by
  have hi : Function.Injective (H.map (RF.map (DerivedCategory.Q.map replacement.w))) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  intro h
  exact fullDerivedClass_ne_zero (hi (by simpa only [modelDerivedClass, map_zero] using h))

example : IsIso (CochainComplex.AbelianInverseSystemDerivedLimit.unit groupModel) :=
  CochainComplex.AbelianInverseSystemDerivedLimit.unit_isIso_of_isKInjective groupModel

example : Mono replacement.w := CochainComplex.SmartInjectiveModel.unit_mono fullOriginal

example : Nonempty ((CochainComplex.InverseSystemUnboundedDerivedHolim.modelLocalizer
    (C := Groups)).arrow.RightResolution (Arrow.mk replacement.w)) :=
  ⟨CochainComplex.AbelianInverseSystemModels.arrowRightResolution replacement.w⟩

end AbelianGroupDerivedLimitFinsupp
