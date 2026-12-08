/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.PrincipalComparison
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.ZMod.Basic

meta import Mathlib.Tactic.NormNum

/-!
# The nonflat scalar source obstruction

The integral principal quotient by six has nonzero first Tor with the
coefficient `Z/6`. Its class is constructed by the inverse of the
principal projective-resolution comparison, and its annihilator reader
returns one. Thus the source-specific cyclic augmentation computation
does not give a homology-preservation claim for arbitrary source modules.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonflatScalarTorControl

private abbrev S := ZMod 6
private abbrev N : ModuleCat.{0} S := ModuleCat.of S S

private def scalarMap : ℤᵐᵒᵖ →+* S where
  toFun x := (x.unop : ℤ)
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := Int.cast_add _ _
  map_mul' x y := by
    change ((y.unop * x.unop : ℤ) : S) = (x.unop : S) * (y.unop : S)
    rw [Int.cast_mul, mul_comm]

private theorem regularSix : IsLeftRegular (6 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h

private abbrev principalSource := ModuleCat.RegularElement.quotient.{0, 0} ℤ 6
private abbrev TorOne := ModuleCat.DerivedTensor.ChangeOfRingsTor.abutment scalarMap N principalSource 1

private def comparison : TorOne ≅
    ModuleCat.DerivedTensor.Principal.annihilator ℤ 6 ((ModuleCat.restrictScalars scalarMap).obj N) :=
  ModuleCat.DerivedTensor.ChangeOfRingsTor.principalAbutmentIso scalarMap 6 regularSix N

private def annihilatorOne :
    ModuleCat.DerivedTensor.Principal.annihilator ℤ 6 ((ModuleCat.restrictScalars scalarMap).obj N) :=
  ⟨1, by
    change (MulOpposite.op (6 : ℤ)) • (1 : (ModuleCat.restrictScalars scalarMap).obj N) = 0
    change (6 : S) * 1 = 0
    norm_num⟩

private def obstruction : TorOne := comparison.inv.hom annihilatorOne

private theorem obstruction_read : (comparison.hom.hom obstruction).val = (1 : S) := by
  have h := ConcreteCategory.congr_hom comparison.inv_hom_id annihilatorOne
  change comparison.hom.hom (comparison.inv.hom annihilatorOne) = annihilatorOne at h
  exact congrArg Subtype.val h

private theorem obstruction_nonzero : obstruction ≠ 0 := by
  intro h
  have hv := congrArg (fun x : TorOne => (comparison.hom.hom x).val) h
  rw [obstruction_read, map_zero] at hv
  change (1 : S) = 0 at hv
  norm_num at hv

private theorem coefficient_nonflat : ¬ Module.Flat ℤ S := by
  intro h
  letI : Module.Flat ℤ S := h
  have hr : IsRegular (6 : ℤ) :=
    ⟨fun _ _ h => mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h,
      fun _ _ h => mul_right_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := S) hr
  have hz : (6 : ℤ) • (1 : S) = (6 : ℤ) • (0 : S) := by norm_num [zsmul_eq_mul]
  have h1 : (1 : S) = 0 := hi hz
  norm_num at h1

example : ¬ Module.Flat ℤ S := coefficient_nonflat
example : (comparison.hom.hom obstruction).val = (1 : S) := obstruction_read
example : obstruction ≠ 0 := obstruction_nonzero

end MathlibExtTest.NonflatScalarTorControl
