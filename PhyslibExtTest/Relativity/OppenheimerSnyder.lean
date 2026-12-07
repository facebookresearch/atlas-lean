/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Relativity.OppenheimerSnyder
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Surface clocks for a unit-mass dust ball -/

open Filter Topology OppenheimerSnyder

-- At M = 1 and initial radius 18, the collapse duration is 36.
example : surfaceRadius 1 36 0 = 18 := by
  convert surfaceRadius_initial (M := 1) (R := 18) (by norm_num) (by norm_num) using 1
  norm_num

-- The surface crosses the gravitational radius before collapse ends.
example : surfaceRadius 1 36 (104 / 3) = 2 := by
  convert (surface_crossing (M := 1) (by norm_num) 36).1 using 1 <;> norm_num

-- Both sides of the crossing are on the same contracting proper-time trajectory.
example : 2 < surfaceRadius 1 36 34 ∧ surfaceRadius 1 36 35 < 2 := by
  have h := strictAntiOn_surfaceRadius (M := 1) (by norm_num) 36
  have hc := (surface_crossing (M := 1) (by norm_num) 36).1
  norm_num at hc
  constructor
  · rw [← hc]
    apply h <;> norm_num [Set.mem_Iic]
  · rw [← hc]
    apply h <;> norm_num [Set.mem_Iic]

-- Emission at x = 2 gives frequency ratio 2, not its reciprocal.
example : deriv (retardedTime 1 36) (76 / 3) = 2 := by
  rw [(hasDerivAt_retardedTime (M := 1) (C := 36) (by norm_num) (by norm_num)).deriv]
  have hx : surfaceParameter 1 36 (76/3) = 2 := by
    unfold surfaceParameter
    rw [show 3 * (36 - 76 / 3 : ℝ) / (4 * 1) = (2 : ℝ) ^ 3 by norm_num]
    exact Real.pow_rpow_inv_natCast (n := 3) (by norm_num) (by decide)
  norm_num [hx]
