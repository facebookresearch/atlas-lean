/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Localization.Away.Basic
public import MathlibExt.Algebra.Category.ModuleCat.ExtensionRestrictionSquare
public import MathlibExtTest.Algebra.Category.ModuleCat.MixedSixScalarSquareTests
public meta import Mathlib.Tactic.NormNum

/-!
# A noninvertible mixed coefficient comparison

The ring square compares ℤ→ℤ[1/3] with the identity integer map and the
further localization ℤ[1/3]→ℤ[1/6]. The mixed extension/restriction map is
computed on the original adjunction units.

For ℤ/6, the first unit class has additive order two and residue reader 1.
The actual mixed comparison kills it, so the map is neither monic nor an
isomorphism. The free integer unit instead has nonzero image with reader 1;
its scalar-three multiple reads 3. On the torsion class, scalar three acts
as the identity before the mixed comparison and is killed afterward.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.MixedSquareTwoLocalizations

open ThreeLocalizationDerivedCoefficients ThreeLocalizationUnitAndBoundary
open MixedSixTwoStageLocalization MixedSixScalarSquare

local notation "f" => algebraMap ℤ A
local notation "s" => algebraMap A B
local notation "d" => s.comp f
local notation "D" => (ModuleCat.extendScalars d : C ⥤ ModuleCat.{0} B)
local notation "Rr" => (ModuleCat.restrictScalars (RingHom.id ℤ) : C ⥤ C)
local notation "Rs" => (ModuleCat.restrictScalars s : ModuleCat.{0} B ⥤ ModuleCat.{0} A)
local notation "eR" => ModuleCat.restrictScalarsId ℤ
local notation "adD" => ModuleCat.extendRestrictScalarsAdj d
local notation "h" => (show d.comp (RingHom.id ℤ) = s.comp f by ext z; rfl)
local notation "β" => (ModuleCat.extendRestrictScalarsSquareMap f (RingHom.id ℤ) d s h :
  Rr ⋙ L ⟶ D ⋙ Rs)

/-- The retained iterated coefficient localization is localization away from six. -/
theorem final_isLocalization_six : IsLocalization.Away (6 : ℤ) B := by
  letI : IsLocalization.Away (algebraMap ℤ A (2 : ℤ)) B := by
    simpa only [map_ofNat] using (inferInstance : IsLocalization.Away (2 : A) B)
  convert IsLocalization.Away.mul' A B (3 : ℤ) (2 : ℤ) using 1 <;> norm_num

/-- The original first unit class, transported only by native identity restriction. -/
def mixedClass : L.obj (Rr.obj mixed) :=
  L.map (eR.inv.app mixed) (firstUnit (1 : ZMod 6))

/-- The original residue reader after the same native identity restriction. -/
def mixedReader : L.obj (Rr.obj mixed) ⟶ twoModule :=
  L.map (eR.hom.app mixed) ≫ firstReader

/-- The transported original unit is detected as 1 by the residue reader. -/
theorem mixedReader_class : mixedReader mixedClass = 1 := by
  have hi := congrArg (fun k : L.obj mixed ⟶ L.obj mixed => k (firstUnit (1 : ZMod 6)))
    (L.mapIso (eR.app mixed)).inv_hom_id
  change firstReader (L.map (eR.hom.app mixed)
    (L.map (eR.inv.app mixed) (firstUnit (1 : ZMod 6)))) = 1
  rw [hi, firstReader_unit, map_one]

/-- The first-stage torsion class is genuinely nonzero before the mixed map. -/
theorem mixedClass_ne_zero : mixedClass ≠ 0 := by
  intro hz
  have hr := mixedReader_class
  rw [hz, map_zero] at hr
  exact (by decide : (1 : ZMod 2) ≠ 0) hr.symm

/-- The transported class is the actual first extension unit of the restricted input. -/
theorem mixedClass_native_unit :
    mixedClass = adj.unit.app (Rr.obj mixed) (eR.inv.app mixed (1 : ZMod 6)) := by
  have hu := congrArg (fun k => k (1 : ZMod 6))
    (adj.unit.naturality (eR.inv.app mixed))
  exact hu.symm

/-- Twice the same original first-stage class is zero. -/
theorem mixedClass_two_smul_zero : (2 : ℕ) • mixedClass = 0 := by
  have hu : (2 : ℕ) • firstUnit (1 : ZMod 6) = 0 := by
    calc
      _ = firstUnit ((2 : ℕ) • (1 : ZMod 6)) := (map_nsmul firstUnit _ _).symm
      _ = 0 := by simpa only [nsmul_eq_mul, mul_one] using firstUnit_two_zero
  simpa only [mixedClass, map_nsmul, map_zero] using
    congrArg (L.map (eR.inv.app mixed)) hu

/-- The original surviving unit has additive order exactly two. -/
theorem mixedClass_order_two : addOrderOf mixedClass = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact addOrderOf_eq_prime mixedClass_two_smul_zero mixedClass_ne_zero

/-- Scalar three acts as the identity on this original two-torsion class. -/
theorem mixedClass_three_smul : (3 : ℕ) • mixedClass = mixedClass := by
  change (2 + 1 : ℕ) • mixedClass = mixedClass
  rw [add_nsmul, mixedClass_two_smul_zero, one_nsmul, zero_add]

/-- The direct final extension is zero on the same six-torsion input. -/
theorem mixed_direct_isZero : IsZero (D.obj mixed) :=
  ((ModuleCat.extendScalarsComp f s).app mixed).isZero_iff.mpr second_target_isZero

/-- The mixed comparison kills the original nonzero unit by its actual unit law. -/
theorem mixed_beta_zero : β.app mixed mixedClass = 0 := by
  rw [mixedClass_native_unit,
    ModuleCat.extendRestrictScalarsSquareMap_unit_apply f (RingHom.id ℤ) d s h]
  exact ((ModuleCat.isZero_iff_subsingleton (D.obj mixed)).mp mixed_direct_isZero).elim _ _

/-- The actual mixed comparison fails to be monic on the original six-torsion module. -/
theorem mixed_beta_not_mono : ¬ Mono (β.app mixed) := by
  intro hm
  letI := hm
  have hi := (ModuleCat.mono_iff_injective (β.app mixed)).mp inferInstance
  exact mixedClass_ne_zero (hi (by simpa only [map_zero] using mixed_beta_zero))

/-- The same mixed comparison is not an isomorphism. -/
theorem mixed_beta_not_isIso : ¬ IsIso (β.app mixed) := by
  intro hi
  letI := hi
  exact mixed_beta_not_mono inferInstance

/-- Scalar three still gives a nonzero source class, but its mixed image is zero. -/
theorem mixed_scalar_three_control :
    (3 : ℕ) • mixedClass ≠ 0 ∧ β.app mixed ((3 : ℕ) • mixedClass) = 0 := by
  rw [mixedClass_three_smul]
  exact ⟨mixedClass_ne_zero, mixed_beta_zero⟩

/-- The free integer unit transported only by identity restriction. -/
def freeClass : L.obj (Rr.obj integers) :=
  L.map (eR.inv.app integers) (adj.unit.app integers (1 : ℤ))

/-- The final free reader is the retained native direct reader under restriction. -/
def freeReader : (D ⋙ Rs).obj integers ⟶ Rs.obj finalModule := Rs.map directReader

/-- The free class is the actual first extension unit on its restricted input. -/
theorem freeClass_native_unit :
    freeClass = adj.unit.app (Rr.obj integers) (eR.inv.app integers (1 : ℤ)) := by
  have hu := congrArg (fun k => k (1 : ℤ))
    (adj.unit.naturality (eR.inv.app integers))
  exact hu.symm

/-- The actual mixed map sends the original free unit to a final class read as 1. -/
theorem freeReader_beta_class : freeReader (β.app integers freeClass) = 1 := by
  change directReader (β.app integers freeClass) = 1
  rw [freeClass_native_unit,
    ModuleCat.extendRestrictScalarsSquareMap_unit_apply f (RingHom.id ℤ) d s h]
  change directReader (adD.unit.app integers (1 : ℤ)) = 1
  rw [directReader_unit, map_one]

/-- The free unit has nonzero image under the same mixed comparison. -/
theorem free_beta_ne_zero : β.app integers freeClass ≠ 0 := by
  intro hz
  have hr := freeReader_beta_class
  rw [hz, map_zero] at hr
  exact one_B_ne_zero hr.symm

/-- The same reader computes the scalar-three free-unit image as 3. -/
theorem free_scalar_three_reader :
    freeReader (β.app integers ((3 : ℕ) • freeClass)) = 3 := by
  rw [map_nsmul, map_nsmul, freeReader_beta_class]
  simp only [nsmul_eq_mul, mul_one]

/-- In contrast to the torsion class, the scalar-three free image remains nonzero. -/
theorem free_scalar_three_ne_zero : β.app integers ((3 : ℕ) • freeClass) ≠ 0 := by
  intro hz
  have hr := free_scalar_three_reader
  rw [hz, map_zero] at hr
  letI : Nontrivial B := ⟨⟨1, 0, one_B_ne_zero⟩⟩
  have h₃ : (3 : B) ≠ 0 := by
    simpa only [map_ofNat] using (three_isUnit.map s).ne_zero
  exact h₃ hr.symm

/-- The mixed comparison on the original module, using only native identity restriction. -/
def originalBeta (N : C) : L.obj N ⟶ (D ⋙ Rs).obj N :=
  L.map (eR.inv.app N) ≫ β.app N

/-- The original first unit class is killed by the actual comparison on Lf(ZMod6). -/
theorem originalBeta_firstUnit_zero : originalBeta mixed (firstUnit (1 : ZMod 6)) = 0 := by
  change β.app mixed mixedClass = 0
  exact mixed_beta_zero

/-- The comparison on the original first-stage module is not monic. -/
theorem originalBeta_not_mono : ¬ Mono (originalBeta mixed) := by
  intro hm
  letI := hm
  have hi := (ModuleCat.mono_iff_injective (originalBeta mixed)).mp inferInstance
  exact firstUnit_one_ne_zero (hi (by simpa only [map_zero] using originalBeta_firstUnit_zero))

/-- The original first-stage mixed comparison is not an isomorphism. -/
theorem originalBeta_not_isIso : ¬ IsIso (originalBeta mixed) := by
  intro hi
  letI := hi
  exact originalBeta_not_mono inferInstance

/-- On the original free integer module the same comparison retains unit 1 with reader 1. -/
theorem originalBeta_freeReader_unit :
    freeReader (originalBeta integers (adj.unit.app integers (1 : ℤ))) = 1 := by
  change freeReader (β.app integers freeClass) = 1
  exact freeReader_beta_class

end MathlibExtTest.MixedSquareTwoLocalizations
