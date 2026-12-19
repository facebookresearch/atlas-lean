/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.TwoTechnologyFunding
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoTechnologyFunding

example : Covers (fun _ : Unit => 2) (fun _ => 3) (fun _ => 3) 0 0 := by
  refine ⟨by simp, fun S => ?_⟩; simp only [sub_zero]; constructor
  · exact Finset.sum_le_sum fun _ _ => (by norm_num : (2 : ℝ) ≤ 3)
  · exact le_rfl
