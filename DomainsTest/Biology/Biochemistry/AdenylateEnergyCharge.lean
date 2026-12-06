/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.AdenylateEnergyCharge
import Mathlib.Tactic.NormNum

open Domains.Biology.Biochemistry.AdenylateEnergyCharge

private def pureAMP : AdenylatePool := ⟨0, 0, 3, by norm_num, by norm_num, by norm_num,
  by norm_num⟩
private def pureADP : AdenylatePool := ⟨0, 4, 0, by norm_num, by norm_num, by norm_num,
  by norm_num⟩
private def pureATP : AdenylatePool := ⟨5, 0, 0, by norm_num, by norm_num, by norm_num,
  by norm_num⟩

example : pureAMP.energyCharge = 0 := pureAMP.energyCharge_eq_zero_iff.2 ⟨rfl, rfl⟩
example : pureADP.energyCharge = 1 / 2 := pureADP.energyCharge_eq_half_iff.2 rfl
example : pureATP.energyCharge = 1 := pureATP.energyCharge_eq_one_iff.2 ⟨rfl, rfl⟩

-- This mixed pool has charge 5/8, not the ATP fraction 3/8.
private def mixed : AdenylatePool := ⟨3, 4, 1, by norm_num, by norm_num, by norm_num,
  by norm_num⟩

example : mixed.energyCharge = 5 / 8 := by
  norm_num [mixed, AdenylatePool.energyCharge]

-- Check the concentrations themselves, not only the unit-invariance identity.
example : (mixed.rescale 1000 (by norm_num)).atp = 3000 ∧
    (mixed.rescale 1000 (by norm_num)).adp = 4000 ∧
    (mixed.rescale 1000 (by norm_num)).amp = 1000 := by
  norm_num [AdenylatePool.rescale, mixed]

example : (mixed.rescale 1000 (by norm_num)).energyCharge = 5 / 8 := by
  rw [AdenylatePool.energyCharge_rescale]
  norm_num [mixed, AdenylatePool.energyCharge]

-- A pure ADP pool and a pool with equal amounts of ATP and AMP need not have
-- the same composition even though both have charge one half.
private def balanced : AdenylatePool := ⟨2, 0, 2, by norm_num, by norm_num, by norm_num,
  by norm_num⟩

example : balanced.energyCharge = pureADP.energyCharge ∧ balanced.atp ≠ pureADP.atp := by
  refine ⟨(balanced.energyCharge_eq_half_iff.2 rfl).trans
    (pureADP.energyCharge_eq_half_iff.2 rfl).symm, ?_⟩
  norm_num [balanced, pureADP]
