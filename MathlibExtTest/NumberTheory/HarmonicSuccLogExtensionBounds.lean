/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.HarmonicExtensionLogBound

open MetaMathlibExt Real

-- At n = 2 the left side is 11/6 and the right side is larger than 20/7.
example : (harmonic 3 : ℝ) < 2 / log 2 := by
  rw [show (harmonic 3 : ℝ) = 11 / 6 by norm_num [harmonic_succ]]
  apply (lt_div_iff₀ (log_pos (by norm_num))).2
  linarith [log_two_lt_d9]

-- At x = 4, one logarithm is bounded above by log z ≤ z − 1, the other by log 4 < 7/5.
example : log (harmonicExtension 4) < 4 / (2 * log 4) := by
  have h₄ : harmonicExtension 4 = 25 / 12 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, harmonicExtension_natCast]
    norm_num [harmonic_succ]
  rw [h₄]
  calc
    log (25 / 12 : ℝ) ≤ 13 / 12 := by
      simpa only [show (25 / 12 : ℝ) - 1 = 13 / 12 by norm_num] using
        log_le_sub_one_of_pos (show 0 < (25 / 12 : ℝ) by norm_num)
    _ < 4 / (2 * log 4) := by
      apply (lt_div_iff₀ (mul_pos (by norm_num) (log_pos (by norm_num)))).2
      rw [log_four_eq]
      linarith [log_two_lt_d9]

example : (harmonic 3 : ℝ) ≤ 2 / log 2 ∧ log (harmonicExtension 4) ≤ 4 / (2 * log 4) :=
  ⟨harmonic_succ_le_and_log_harmonicExtension_le.1 2 (by norm_num),
    harmonic_succ_le_and_log_harmonicExtension_le.2 4 le_rfl⟩
