/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Relativity.SchwarzschildCausalCone
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Linarith

/-! # Causal segments at and below the unit-mass Schwarzschild horizon -/

open Set Schwarzschild

-- The outgoing radial null generator can remain exactly at the horizon.
example {a b : ℝ} (h : a ≤ b) : (fun _ : ℝ => (2 : ℝ)) b ≤ 2 * 1 := by
  apply no_outward_crossing (M := 1) (a := a) (w := fun _ => 0) (v := fun _ => 0) (by norm_num) h
  · exact continuousOn_const
  · exact fun t _ => hasDerivAt_const t _
  · exact fun _ _ => by norm_num
  · exact fun _ _ => by norm_num
  · norm_num

-- A nonradial timelike segment with r(t) = 2 - t and transverse speed 1/2
-- starts on the horizon and enters the positive-radius interior.
example : (fun t : ℝ => 2 - t) (1 / 4) ≤ 2 * 1 := by
  apply no_outward_crossing (M := 1) (a := 0) (w := fun _ => -1) (v := fun _ => 1 / 2)
    (by norm_num) (by norm_num)
  · exact (continuous_const.sub continuous_id).continuousOn
  · intro t _
    simpa using (hasDerivAt_id t).const_sub 2
  · intro t h
    linarith [h.2]
  · intro t h
    have ht : 0 < 2 - t := by linarith [h.2]
    have ha : (1 : ℝ) ≤ 2 / (2 - t) := (le_div_iff₀ ht).mpr (by linarith [h.1])
    have hb : 2 / (2 - t) ≤ (3 / 2 : ℝ)^2 := (div_le_iff₀ ht).mpr (by linarith [h.2])
    have hs := Real.sq_sqrt (show 0 ≤ 2 / (2-t) by positivity)
    have hn := Real.sqrt_nonneg (2 / (2 - t))
    have hlow : 1 ≤ Real.sqrt (2 / (2 - t)) := by nlinarith
    have hhigh : Real.sqrt (2 / (2 - t)) ≤ 3 / 2 := by nlinarith
    change (-1 + Real.sqrt (2 * 1 / (2 - t))) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ 1
    rw [mul_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hhigh)]
  · norm_num
