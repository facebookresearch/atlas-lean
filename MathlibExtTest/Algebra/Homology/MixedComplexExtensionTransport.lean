/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.AdjunctionTransport
public import MathlibExtTest.Algebra.Homology.MixedComplexRestrictionTensor

/-!
# Strong mixed tensor transport across a nonexact scalar extension

For ℤ → (ZMod 2)[X], the native scalar extension is strong tensor but sends
the injective multiplication-by-two map to a map with nonzero kernel.
The degree-one B and the transported extension/restriction adjunction
remain the original mapped operators and original unit.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex
open scoped TensorProduct ChangeOfRings

namespace MixedComplexExtensionTransportTests

open MixedComplexRestrictionTensorTests

abbrev ZV := ModuleCat.of ℤ ℤ

def integerChain : ChainComplex (ModuleCat ℤ) ℕ where
  X _ := ZV
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- The original integral mixed operator is alternating identity and zero. -/
def ZM : MixedComplex (ModuleCat ℤ) where
  underlying := integerChain
  B n := if n % 2 = 0 then 𝟙 ZV else 0
  B_sq n := by
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h, h']
  B_b_zero := by simp
  anticomm n := by simp

def twice : ZM ⟶ ZM where
  underlying :=
    { f _ := (2 : ℤ) • 𝟙 ZV
      comm' _ _ _ := by simp [integerChain] }
  comm_B' n := by
    change (2 : ℤ) • 𝟙 ZV ≫ (if n % 2 = 0 then 𝟙 ZV else 0) =
      (if n % 2 = 0 then 𝟙 ZV else 0) ≫ (2 : ℤ) • 𝟙 ZV
    split_ifs <;> simp

theorem twice_zero_injective : Function.Injective (twice.underlying.f 0) := by
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h

abbrev EZM := extend.mapMixedComplexObj ZM
abbrev extendedTwice := extend.mapMixedComplexMap twice

/-- A standard pure tensor in the actual native extension module. -/
def oneClass : EZM.underlying.X 0 := (1 : A) ⊗ₜ[ℤ,scalarMap] (1 : ℤ)

/-- The independent native scalar-unit decoder. -/
def scalarReader : EZM.underlying.X 0 ⟶ V := by
  letI : Algebra ℤ A := scalarMap.toAlgebra
  exact ModuleCat.ofHom (AlgebraTensorModule.rid ℤ A A).toLinearMap

theorem scalarReader_oneClass : scalarReader oneClass = 1 := by
  letI : Algebra ℤ A := scalarMap.toAlgebra
  simp [scalarReader, oneClass, AlgebraTensorModule.rid_tmul]

theorem oneClass_nonzero : oneClass ≠ 0 := by
  intro h
  have hx := scalarReader_oneClass
  rw [h] at hx
  norm_num at hx

/-- The actual extended multiplication-by-two map kills the standard class,
using the tensor balancing relation and characteristic two. -/
theorem extendedTwice_kills_oneClass : extendedTwice.underlying.f 0 oneClass = 0 := by
  change extend.map ((2 : ℤ) • 𝟙 ZV) ((1 : A) ⊗ₜ[ℤ,scalarMap] (1 : ℤ)) = 0
  rw [ModuleCat.ExtendScalars.map_tmul]
  change (1 : A) ⊗ₜ[ℤ,scalarMap] ((2 : ℤ) • (1 : ℤ)) = 0
  rw [← TensorProduct.smul_tmul]
  have hz : (2 : ℤ) •
      (1 : (ModuleCat.restrictScalars scalarMap).obj (ModuleCat.of A A)) = 0 := by
    rw [ModuleCat.restrictScalars.smul_def]
    norm_num [scalarMap]
  rw [hz, TensorProduct.zero_tmul]

theorem extendedTwice_not_injective : ¬ Function.Injective (extendedTwice.underlying.f 0) := by
  intro h
  exact oneClass_nonzero (h (by simpa using extendedTwice_kills_oneClass))

/-- Strong tensor transport does not assert exactness of scalar extension. -/
def extensionTensorIso : MixedComplex.tensorObj EZM EZM ≅
    extend.mapMixedComplexObj (MixedComplex.tensorObj ZM ZM) :=
  MixedComplex.tensorMapIso extend ZM ZM

theorem extensionTensor_isIso : IsIso (MixedComplex.tensorMap extend ZM ZM) := by
  rw [← MixedComplex.tensorMapIso_hom extend ZM ZM]
  infer_instance

/-- The original integral B0 becomes the original nonzero native identity. -/
theorem extended_B_zero_oneClass : EZM.B 0 oneClass = oneClass := by
  change extend.map (𝟙 ZV) oneClass = oneClass
  rw [extend.map_id]

/-- The native extension/restriction adjunction is lifted to actual mixed maps. -/
def mixedAdjunction : extend.mapMixedComplex ⊣ restrict.mapMixedComplex :=
  (ModuleCat.extendRestrictScalarsAdj scalarMap).mapMixedComplex

theorem mixedAdjunction_unit_one :
    (mixedAdjunction.unit.app ZM).underlying.f 0 (1 : ℤ) = oneClass := by
  rw [show (mixedAdjunction.unit.app ZM).underlying.f 0 =
    (ModuleCat.extendRestrictScalarsAdj scalarMap).unit.app ZV from
      Adjunction.mixedUnit_app_f _ ZM 0]
  exact ModuleCat.extendRestrictScalarsAdj_unit_app_apply scalarMap ZV (1 : ℤ)

example : Function.Injective (twice.underlying.f 0) := twice_zero_injective
example : oneClass ≠ 0 := oneClass_nonzero
example : extendedTwice.underlying.f 0 oneClass = 0 := extendedTwice_kills_oneClass
example : ¬ Function.Injective (extendedTwice.underlying.f 0) := extendedTwice_not_injective
example : IsIso (MixedComplex.tensorMap extend ZM ZM) := extensionTensor_isIso
example : EZM.B 0 oneClass = oneClass := extended_B_zero_oneClass
example : (mixedAdjunction.unit.app ZM).underlying.f 0 (1 : ℤ) = oneClass := mixedAdjunction_unit_one

end MixedComplexExtensionTransportTests
