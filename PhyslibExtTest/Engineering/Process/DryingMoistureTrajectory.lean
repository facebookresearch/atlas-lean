/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import PhyslibExt.Engineering.Process.DryingMoistureTrajectory

/-! # Drying moisture trajectory checks -/

open Engineering.Process.Drying Real Set

-- With initial moisture 7, critical moisture 3 and rate 2, the switch is at time 2.
-- The falling branch at time 3 has decayed for one time unit, not three.
example : moistureTrajectory 1 3 7 2 2 0 = 7 ∧
    moistureTrajectory 1 3 7 2 2 1 = 5 ∧
    moistureTrajectory 1 3 7 2 2 2 = 3 ∧
    moistureTrajectory 1 3 7 2 2 3 = 1 + 2 * exp (-2) := by
  rw [moistureTrajectory_of_critical_lt_initial (by norm_num : (3 : ℝ) < 7)]
  norm_num [piecewise]

-- The exponential factor is strictly positive arbitrarily far into the falling stage.
example (t : ℝ) (ht : 2 < t) : 1 < moistureTrajectory 1 3 7 2 2 t := by
  rw [moistureTrajectory_of_critical_lt_initial (by norm_num : (3 : ℝ) < 7)]
  norm_num only [show ((7 : ℝ) - 3) / 2 = 2 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num]
  rw [piecewise_eq_of_notMem _ _ _ (not_le.mpr ht)]
  exact lt_add_of_pos_right _ (mul_pos (by norm_num) (exp_pos _))

-- Starting at the critical moisture takes the unshifted exponential, even though the
-- unused constant slope is -2 and the initial falling slope is -6.
example : moistureTrajectory 1 3 3 2 3 0 = 3 ∧
    moistureTrajectory 1 3 3 2 3 1 = 1 + 2 * exp (-3) := by
  rw [moistureTrajectory_of_initial_le_critical (by norm_num : (3 : ℝ) ≤ 3)]
  norm_num

-- A strictly subcritical start uses its own initial excess (2 - 1), not (3 - 1).
example : moistureTrajectory 1 3 2 2 3 1 = 1 + exp (-3) := by
  rw [moistureTrajectory_of_initial_le_critical (by norm_num : (2 : ℝ) ≤ 3)]
  norm_num

-- At equilibrium the excess is zero at every time.
example (t : ℝ) : moistureTrajectory 1 3 1 2 3 t = 1 := by
  rw [moistureTrajectory_of_initial_le_critical (by norm_num : (1 : ℝ) ≤ 3)]
  simp
