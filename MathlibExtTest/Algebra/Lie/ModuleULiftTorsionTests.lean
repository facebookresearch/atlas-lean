/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.ModuleULift
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Nonfree torsion coefficients under Lie-module lifting

Z acts on ZMod 6 by scalar multiplication and its commutator bracket on Z is zero. The action
of 2 on 1 is the nonzero element 2. Lifting, removing and flattening coefficient universes retain
that value, and the equivariant multiplication-by 2 map retains its action. The coefficient
module is not free over Z, as the actual nonzero unit is killed by 6.
-/

@[expose] public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExtTest.LieModuleULiftTorsion

private abbrev M := ZMod 6
private instance : LieRingModule ℤ M where
  bracket x m := x • m
  add_lie x y m := add_smul x y m
  lie_add x m n := smul_add x m n
  leibniz_lie x y m := by
    change x • (y • m) = (x * y - y * x) • m + y • (x • m)
    rw [smul_smul, smul_smul, mul_comm x y, sub_self, zero_smul, zero_add]
private instance : LieModule ℤ ℤ M where
  smul_lie r x m := by
    change (r * x) • m = r • (x • m)
    exact mul_smul r x m
  lie_smul r x m := by
    change x • (r • m) = r • (x • m)
    rw [smul_smul, smul_smul, mul_comm]

private def twice : M →ₗ⁅ℤ,ℤ⁆ M where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' := by
    intro x m
    change (2 : ℤ) • (x • m) = x • ((2 : ℤ) • m)
    rw [smul_smul, smul_smul, mul_comm]

example : ⁅(2 : ℤ), (1 : M)⁆ = (2 : M) := by
  change (2 : ℤ) • (1 : M) = 2
  norm_num
example : ⁅(2 : ℤ), (ULift.up (1 : M) : ULift.{1} M)⁆ = ULift.up (2 : M) := by
  rw [ULift.lie_up]
  congr 1
example : (ULift.downLieModuleHom ℤ M ℤ)
    ⁅(2 : ℤ), (ULift.up (1 : M) : ULift.{1} M)⁆ = (2 : M) := by
  change (2 : ℤ) • (1 : M) = 2
  norm_num
example : (LieModuleHom.ulift twice : ULift.{1} M →ₗ⁅ℤ,ℤ⁆ ULift.{1} M)
    (ULift.up (1 : M)) = ULift.up (2 : M) := by
  rw [LieModuleHom.ulift_up]
  congr 1
example : (ULift.flattenLieModuleEquiv ℤ M ℤ :
    ULift.{2} (ULift.{1} M) ≃ₗ⁅ℤ,ℤ⁆ ULift.{2} M)
      (ULift.up (ULift.up (2 : M))) = ULift.up (2 : M) := rfl
example : (ULift.lieModuleEquiv ℤ M ℤ : ULift.{1} M ≃ₗ⁅ℤ,ℤ⁆ M)
    (ULift.up (2 : M)) = (2 : M) := rfl
example : (LieModuleHom.ulift twice : ULift.{1} M →ₗ⁅ℤ,ℤ⁆ ULift.{1} M)
    (ULift.up (1 : M)) ≠ 0 := by
  intro h
  have hv := congrArg ULift.down h
  change (2 : ℤ) • (1 : M) = 0 at hv
  have hval := congrArg (fun m : ZMod 6 => m.val) hv
  norm_num [ZMod.val_two_eq_two_mod] at hval
example : (6 : ℤ) • (1 : M) = 0 := by
  norm_num
  exact ZMod.natCast_self 6

example : ¬ Module.Free ℤ M := by
  intro hFree
  let : Module.Free ℤ M := hFree
  let b := Module.Free.chooseBasis ℤ M
  have hs : (6 : ℤ) • b.repr (1 : M) = 0 := by
    have h6 : (6 : ℤ) • (1 : M) = 0 := by
      norm_num
      exact ZMod.natCast_self 6
    rw [← map_smul, h6, map_zero]
  have hz : b.repr (1 : M) = 0 := by
    ext i
    have hi := congrArg (fun f => f i) hs
    change (6 : ℤ) * (b.repr (1 : M)) i = 0 at hi
    exact (mul_eq_zero.mp hi).resolve_left (by norm_num)
  have hM : (1 : M) = 0 := b.repr.injective (hz.trans b.repr.map_zero.symm)
  have hval := congrArg (fun m : ZMod 6 => m.val) hM
  norm_num [ZMod.val_one_eq_one_mod] at hval

end MathlibExtTest.LieModuleULiftTorsion
