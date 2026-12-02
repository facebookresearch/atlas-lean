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

-- The empty word still has unit mass, even when the sign is genuinely randomized.
example : randomSignJointMass (1 / 2) (fun _ : BoolCube 0 ↦ 1 / 2) true (fun i ↦ i.elim0) =
    3 / 4 := by
  norm_num [randomSignJointMass, signMass, cubeVal, bitFlipMass]

-- A deterministic sign reveals its input bit at zero noise. Here the expected matching atom
-- has mass one half, whereas the mismatching atom has mass zero.
example : randomSignJointMass 0 (cubeVal ∘ (fun x : BoolCube 1 ↦ x 0)) true (fun _ ↦ true) =
      1 / 2 ∧
    randomSignJointMass 0 (cubeVal ∘ (fun x : BoolCube 1 ↦ x 0)) true (fun _ ↦ false) = 0 := by
  have oneBit (f : BoolCube 1 → ℝ) : (∑ x, f x) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    let e : BoolCube 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [← e.symm.sum_comp f, Fintype.sum_bool]
    exact add_comm _ _
  rw [randomSignJointMass_statistic, randomSignJointMass_statistic]
  norm_num [oneBit, bitFlipMass]
