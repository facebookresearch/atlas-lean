/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.ProcessCapability
import Mathlib.Tactic.NormNum

open ProbabilityTheory.ProcessCapability

example : cp 7 13 1 = 1 := by
  norm_num [cp]

example : cpk 7 13 10 1 = 1 := by
  norm_num [cpk, min_def]

-- Above the midpoint, the upper specification limit is the closer one.
example : cpk 7 13 11 1 = 2 / 3 := by
  norm_num [cpk, min_def]

-- Below the midpoint, the lower specification limit is the closer one.
example : cpk 7 13 8 1 = 1 / 3 := by
  norm_num [cpk, min_def]

example : cpk 7 13 14 1 = -(1 / 3) := by
  norm_num [cpk, min_def]

example : cp 8 8 2 = 0 := by
  norm_num [cp]

example : cpk 8 8 8 2 = 0 := by
  norm_num [cpk, min_def]

example : cpk 8 8 9 2 = -(1 / 6) := by
  norm_num [cpk, min_def]

-- The change of units y = -5 + 3x takes [7, 13] to [16, 34].
example : cp 16 34 3 = 1 := by
  have h := cp_affine_pos (lsl := 7) (usl := 13) (σ := 1) (b := 3) (-5)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [h]
  norm_num [cp]

example : cpk 16 34 28 3 = 2 / 3 := by
  have h := cpk_affine_pos (lsl := 7) (usl := 13) (μ := 11) (σ := 1) (b := 3) (-5)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [h]
  norm_num [cpk, min_def]

example : (-5 : ℝ) + 3 * 7 ≤ -5 + 3 * 13 ∧ (-5 : ℝ) + 3 * 13 ≤ -5 + 3 * 13 :=
  (pass_iff_affine_pos (lsl := 7) (usl := 13) (x := 13) (b := 3) (-5)
    (by norm_num)).mp (by norm_num)

-- The change y = 5 - 2x takes the old lower endpoint to the new upper endpoint.
example : (5 : ℝ) + (-2) * 13 ≤ 5 + (-2) * 7 ∧ (5 : ℝ) + (-2) * 7 ≤ 5 + (-2) * 7 :=
  (pass_iff_affine_neg (lsl := 7) (usl := 13) (x := 7) (b := -2) 5
    (by norm_num)).mp (by norm_num)

-- A value strictly above the old upper limit falls strictly below the new lower limit.
example : ¬ ((5 : ℝ) + (-2) * 13 ≤ 5 + (-2) * 14 ∧ (5 : ℝ) + (-2) * 14 ≤ 5 + (-2) * 7) := by
  intro hx
  have h := (pass_iff_affine_neg (lsl := 7) (usl := 13) (x := 14) (b := -2) 5
    (by norm_num)).mpr hx
  norm_num at h
