/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RandomSignCube

open BooleanCube

-- Negative correlation is not obtained by a flip rate at most one half. At flip rate one
-- even the only coordinate is certainly reversed.
example : bitFlipMass 1 (fun _ : Fin 1 ↦ true) (fun _ ↦ false) = 1 := by
  norm_num [bitFlipMass]

-- The normalized PMF, not just its real-valued mass formula, distinguishes the two signs
-- of a genuinely randomized profile even on the empty word.
example : let u := fun _ : BoolCube 0 ↦ (1 / 2 : ℝ)
    let p := randomSignJoint (1 / 2) (by constructor <;> norm_num) u
      (by intro x; constructor <;> norm_num [u])
    p (true, fun i ↦ i.elim0) = ENNReal.ofReal (3 / 4) ∧
      p (false, fun i ↦ i.elim0) = ENNReal.ofReal (1 / 4) := by
  dsimp only
  simp only [randomSignJoint_apply]
  norm_num [randomSignJointMass, signMass, cubeVal, bitFlipMass]

private theorem oneBit (f : BoolCube 1 → ℝ) :
    (∑ x, f x) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let e : BoolCube 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← e.symm.sum_comp f, Fintype.sum_bool]
  exact add_comm _ _

-- A deterministic sign reveals its input bit at zero noise. Here the expected matching atom
-- has mass one half, whereas the mismatching atom has mass zero.
example : randomSignJointMass 0 (cubeVal ∘ (fun x : BoolCube 1 ↦ x 0)) true (fun _ ↦ true) =
      1 / 2 ∧
    randomSignJointMass 0 (cubeVal ∘ (fun x : BoolCube 1 ↦ x 0)) true (fun _ ↦ false) = 0 := by
  rw [randomSignJointMass_statistic, randomSignJointMass_statistic]
  norm_num [oneBit, bitFlipMass]

-- At zero noise the sign of a single unbiased bit reveals that bit: one bit is log 2 nats.
example : randomSignMutualInfo 0 (by constructor <;> norm_num)
    (cubeVal ∘ (fun x : BoolCube 1 ↦ x 0))
    (by intro x; cases h : x 0 <;> norm_num [Function.comp_def, h, cubeVal]) = Real.log 2 := by
  rw [randomSignMutualInfo, InformationTheory.mutualInfo_eq_sum]
  simp only [toReal_randomSignJoint_apply, randomSignJointMass_statistic, Fintype.sum_bool, oneBit]
  norm_num [bitFlipMass]
  ring
