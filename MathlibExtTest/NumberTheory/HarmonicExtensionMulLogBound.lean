/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.HarmonicExtensionLogBound

open MetaMathlibExt Real

-- At the endpoint the product is at most 325/144 and the corrected quotient exceeds 24/7.
example : harmonicExtension 4 * log (harmonicExtension 4) < 4 ^ 2 / (4 + 6 / π ^ 2) := by
  have h₄ : harmonicExtension 4 = 25 / 12 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, harmonicExtension_natCast]
    norm_num [harmonic_succ]
  rw [h₄]
  have hlog := log_le_sub_one_of_pos (show 0 < (25 / 12 : ℝ) by norm_num)
  have hπ : (9 : ℝ) < π ^ 2 := by nlinarith [pi_gt_three]
  have hden : 4 + 6 / π ^ 2 < 14 / 3 := by
    have hcorr : 6 / π ^ 2 < (2 / 3 : ℝ) := by
      apply (div_lt_iff₀ (by positivity)).2
      linarith
    linarith
  calc
    (25 / 12 : ℝ) * log (25 / 12) ≤ 325 / 144 := by linarith
    _ < 4 ^ 2 / (4 + 6 / π ^ 2) := by
      apply (lt_div_iff₀ (by positivity)).2
      linarith

example : harmonicExtension (9 / 2) * log (harmonicExtension (9 / 2)) <
    (9 / 2) ^ 2 / (9 / 2 + 6 / π ^ 2) :=
  harmonicExtension_mul_log_lt (9 / 2) (by norm_num)
