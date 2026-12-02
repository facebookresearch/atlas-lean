/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.HelfrichSphereStrictStability
import Mathlib.Tactic.NormNum

open WantedExt.Biology.Biophysics.HelfrichSphereStabilityWanted
open Domains.Biology.Biophysics.HelfrichSphereStrictStability

private def degreeTwo (l : ℕ) (m : Fin (2 * l + 1)) : ℂ :=
  if l = 2 ∧ m.val = 0 then 1 else 0

-- Independently, the critical pressure is 12 and a unit degree-two mode has weight 2(12 - p).
example : criticalPressure 1 0 1 = 12 := by
  have h := criticalPressure_mul_cube 1 0 1 (by norm_num)
  norm_num at h ⊢
  exact h

private theorem degreeTwo_variation (p : ℝ) :
    secondVariation 1 0 1 p 3 degreeTwo = 2 * (12 - p) := by
  have hc : criticalPressure 1 0 1 = 12 := by
    have h := criticalPressure_mul_cube 1 0 1 (by norm_num)
    norm_num at h ⊢
    exact h
  rw [secondVariation_single_mode 1 0 1 p (0 : Fin (2 * 2 + 1)) (by decide)]
  · rw [modeCoeff_eq_pressureGap _ _ _ _ _ (by norm_num), hc]
    norm_num [degreeTwo]
  · intro i _ n hn
    rcases hn with hn | hn
    · simp [degreeTwo, hn]
    · simp only [Fin.val_zero] at hn
      simp [degreeTwo, hn]

example : secondVariation 1 0 1 11 3 degreeTwo = 2 := by
  rw [degreeTwo_variation]
  norm_num

example : secondVariation 1 0 1 12 3 degreeTwo = 0 := by
  rw [degreeTwo_variation]
  norm_num

example : secondVariation 1 0 1 13 3 degreeTwo = -2 := by
  rw [degreeTwo_variation]
  norm_num

example : 0 < secondVariation 1 0 1 11 3 degreeTwo := by
  have hc : (11 : ℝ) < criticalPressure 1 0 1 := by
    have h := criticalPressure_mul_cube 1 0 1 (by norm_num)
    norm_num at h
    rw [h]
    norm_num
  exact (secondVariation_pos_iff 1 0 1 11 (by norm_num) (by norm_num)).mpr hc
    3 degreeTwo (by simp [degreeTwo]) (fun m => by simp [degreeTwo])
    ⟨2, by decide, 0, by simp [degreeTwo]⟩
