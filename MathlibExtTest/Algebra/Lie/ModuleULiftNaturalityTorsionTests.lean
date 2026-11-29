/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.ModuleULiftNaturality
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Joint Lie maps on torsion coefficients in different universes

The source Lie action on ZMod 6 is [x,m]=(2x) • m, obtained by native pullback along the
nonidentity Lie map x↦2x. The target coefficient is a separate universe lift with its usual
integer action. Its inclusion intertwines the two actions along that Lie map. Independent
coefficient lifts and height changes preserve the actual nonzero values 1 and 2; a separate
coefficient map doubles 1 to 2 and kills 3. No freeness or flatness assumption is used.
-/

@[expose] public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.LieModuleULiftNaturality

private def twiceLie : ℤ →ₗ⁅ℤ⁆ ℤ where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
    change (2 : ℤ) • (0 : ℤ) = 0
    exact smul_zero (2 : ℤ)

private abbrev M := ZMod 6
private abbrev N := ULift.{1} (ZMod 6)

private instance sourceAction : LieRingModule ℤ M :=
  letI : LieRingModule ℤ M := LieRingModule.ofAssociativeModule
  LieRingModule.compLieHom M twiceLie

private instance (priority := 2000) targetAction : LieRingModule ℤ N :=
  LieRingModule.ofAssociativeModule

private def inclusion : M →ₗ[ℤ] N :=
  (ULift.moduleEquiv : N ≃ₗ[ℤ] M).symm.toLinearMap

private theorem inclusion_intertwines (x : ℤ) (m : M) :
    inclusion ⁅x, m⁆ = ⁅twiceLie x, inclusion m⁆ := rfl

private def coefficientTwice : M →ₗ⁅ℤ,ℤ⁆ M where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x m
    change (2 : ℤ) • ((twiceLie x) • m) = (twiceLie x) • ((2 : ℤ) • m)
    rw [smul_smul, smul_smul, mul_comm]

example : twiceLie 2 = 4 := by
  change (2 : ℤ) • (2 : ℤ) = 4
  norm_num

example : ⁅(1 : ℤ), (1 : M)⁆ = (2 : M) := by
  change (2 : ℤ) • (1 : M) = 2
  norm_num

example : ⁅(1 : ℤ), (ULift.up (1 : M) : N)⁆ = ULift.up (1 : M) := by
  change ULift.up ((1 : ℤ) • (1 : M)) = ULift.up (1 : M)
  rw [one_smul]

example : (LieHom.jointULiftMap twiceLie inclusion inclusion_intertwines :
    ULift.{2} M →ₗ[ℤ] ULift.{3} N) (ULift.up (1 : M)) =
      ULift.up (ULift.up (1 : M)) := rfl

example : (LieHom.jointULiftMap twiceLie inclusion inclusion_intertwines :
    ULift.{2} M →ₗ[ℤ] ULift.{3} N) ⁅(1 : ℤ), (ULift.up (1 : M) : ULift.{2} M)⁆ =
      ULift.up (ULift.up (2 : M)) := by
  change ULift.up (ULift.up ((2 : ℤ) • (1 : M))) = ULift.up (ULift.up (2 : M))
  congr 2

example : (LieHom.jointULiftMap twiceLie inclusion inclusion_intertwines :
    ULift.{2} M →ₗ[ℤ] ULift.{3} N) (ULift.up (1 : M)) ≠ 0 := by
  intro h
  have hv := congrArg (fun x : ULift.{3} N => x.down.down) h
  change (1 : M) = 0 at hv
  have hval := congrArg (fun m : ZMod 6 => m.val) hv
  norm_num [ZMod.val_one_eq_one_mod] at hval

example : (LieModuleHom.uliftAt coefficientTwice :
    ULift.{2} M →ₗ⁅ℤ,ℤ⁆ ULift.{4} M) (ULift.up (1 : M)) = ULift.up (2 : M) := by
  change ULift.up ((2 : ℤ) • (1 : M)) = ULift.up (2 : M)
  congr 1

example : (LieModuleHom.uliftAt coefficientTwice :
    ULift.{2} M →ₗ⁅ℤ,ℤ⁆ ULift.{4} M) (ULift.up (3 : M)) = 0 := by
  change ULift.up ((2 : ℤ) • (3 : M)) = ULift.up (0 : M)
  congr 1

example : (ULift.lieModuleHeightEquiv ℤ ℤ N :
    ULift.{3} N ≃ₗ⁅ℤ,ℤ⁆ ULift.{5} N)
      ((LieHom.jointULiftMap twiceLie inclusion inclusion_intertwines :
        ULift.{2} M →ₗ[ℤ] ULift.{3} N) (ULift.up (1 : M))) =
      ULift.up (ULift.up (1 : M)) := rfl

example : (ULift.flattenLieModuleEquiv ℤ M ℤ :
    ULift.{5} (ULift.{4} M) ≃ₗ⁅ℤ,ℤ⁆ ULift.{5} M)
      ((LieModuleHom.uliftAt (LieModuleHom.uliftAt coefficientTwice :
        ULift.{2} M →ₗ⁅ℤ,ℤ⁆ ULift.{4} M) :
          ULift.{3} (ULift.{2} M) →ₗ⁅ℤ,ℤ⁆ ULift.{5} (ULift.{4} M))
        (ULift.up (ULift.up (1 : M)))) = ULift.up (2 : M) := by
  change ULift.up ((2 : ℤ) • (1 : M)) = ULift.up (2 : M)
  congr 1

end MathlibExtTest.LieModuleULiftNaturality
