/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.StandbySeatBuyback
import Mathlib.Tactic

open MathlibExt.GameTheory.StandbySeatBuyback

example : (accounts 4 2 1 2).2 = 1 / 2 := by
  dsimp [accounts]; rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 2) (g := fun x : ℝ => x)
    (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
    intervalIntegral.integral_const, integral_id]; norm_num
