/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# Actual nonexact dyadic coextension data

The coefficient functor is the native coextension from integer modules to
𝔽₂-modules, right adjoint to exact scalar restriction. Its source is the
actual injective integer module ℚ/ℤ. The original half-period gives a nonzero
coextension element through the literal integer-linear map 𝔽₂→ℚ/ℤ.

Multiplication by two is an actual epimorphism on ℚ/ℤ and has zero native
coextension map. Thus this right coefficient functor fails to preserve
epimorphisms. The nonzero element and exact scalar readouts will be used by
the derived inverse-limit client without assuming exactness of coextension.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace DerivedCoextensionDyadicData

abbrev k := ZMod 2
abbrev C := ModuleCat.{0} ℤ
abbrev D := ModuleCat.{0} k
abbrev Circle := AddCircle (1 : ℚ)
abbrev M : C := ModuleCat.of ℤ Circle

local instance : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩

instance M_injective : Injective M :=
  (AddCommGrpCat.injective_as_module_iff Circle).mpr inferInstance

def ringMap : ℤ →+* k := Int.castRingHom k
abbrev L : D ⥤ C := ModuleCat.restrictScalars ringMap
abbrev F : C ⥤ D := ModuleCat.coextendScalars ringMap
def adj : L ⊣ F := ModuleCat.restrictCoextendScalarsAdj ringMap

def half : M := ((1 / 2 : ℚ) : Circle)

theorem half_ne_zero : half ≠ 0 := by
  intro h
  have hh : (1 / 2 : ℚ) = 0 :=
    (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℚ)) (a := (1 / 2 : ℚ))
      (by constructor <;> norm_num)).mp h
  norm_num at hh

theorem twice_half_zero : (2 : ℤ) • half = 0 := by
  change (2 : ℤ) • ((1 / 2 : ℚ) : Circle) = 0
  rw [← AddCircle.coe_zsmul]
  norm_num [zsmul_eq_mul, AddCircle.coe_period]

theorem half_add_half_zero : half + half = 0 := by
  simpa only [two_zsmul] using twice_half_zero

def bitValue (x : k) : M := if x = 0 then 0 else half

def bitHom : k →+ M where
  toFun := bitValue
  map_zero' := by simp only [bitValue, if_pos rfl]
  map_add' x y := by
    fin_cases x <;> fin_cases y <;> norm_num [bitValue, half_add_half_zero]

abbrev S : D := ModuleCat.of k k

/-- The native full integer-module forgetful functor earns the original
integer-linear map from the literal additive dyadic map. -/
def restrictionMap : L.obj S ⟶ M :=
  (forget₂ C AddCommGrpCat).preimage (AddCommGrpCat.ofHom bitHom)

@[simp]
theorem restrictionMap_read (x : k) : restrictionMap.hom x = bitValue x :=
  congrArg (fun f => f.hom x) ((forget₂ C AddCommGrpCat).map_preimage (AddCommGrpCat.ofHom bitHom))

/-- This is the actual native coextension element represented by the
original integer-linear dyadic map. -/
def coefficient : F.obj M :=
  (ModuleCat.CoextendScalars.equiv ringMap M).symm restrictionMap.hom

@[simp]
theorem coefficient_read (x : k) : coefficient x = bitValue x := restrictionMap_read x

theorem coefficient_read_one : coefficient (1 : k) = half := by
  rw [coefficient_read]
  norm_num [bitValue]

theorem coefficient_ne_zero : coefficient ≠ 0 := by
  intro h
  exact half_ne_zero (by
    have hh := congrArg (fun x : F.obj M => x (1 : k)) h
    simpa only [coefficient_read_one] using hh)

def twice : M ⟶ M := (2 : ℤ) • 𝟙 M

instance twice_epi : Epi twice := by
  apply (ModuleCat.epi_iff_surjective twice).mpr
  intro x
  refine ⟨DivisibleBy.div x (2 : ℤ), ?_⟩
  exact DivisibleBy.div_cancel x (by norm_num : (2 : ℤ) ≠ 0)

/-- The actual native right coefficient map kills multiplication by two. -/
theorem coextension_twice_map_zero (N : C) : F.map ((2 : ℤ) • 𝟙 N) = 0 := by
  ext g
  apply ModuleCat.CoextendScalars.ext
  ext x
  change (2 : ℤ) • g x = 0
  have h := (ModuleCat.CoextendScalars.equiv ringMap N g).map_smul (2 : ℤ) x
  have hx : (2 : ℤ) • (x : L.obj S) = 0 := by
    change ringMap 2 * x = 0
    norm_num [ringMap]
  rw [hx, map_zero] at h
  exact h.symm

theorem coextension_twice_zero : F.map twice = 0 := coextension_twice_map_zero M

/-- The original epi and nonzero coefficient element prove nonexactness
of the actual right adjoint; exactness is required only of its left adjoint. -/
theorem not_preservesEpimorphisms : ¬ F.PreservesEpimorphisms := by
  intro hF
  haveI := hF
  haveI : Epi (F.map twice) := inferInstance
  have hz : IsZero (F.obj M) := IsZero.of_epi_eq_zero _ coextension_twice_zero
  exact coefficient_ne_zero
    (congrArg (fun f => f.hom coefficient) (hz.eq_of_src (𝟙 _) 0))

end DerivedCoextensionDyadicData
