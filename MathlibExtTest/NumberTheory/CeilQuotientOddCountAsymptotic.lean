/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.FloorQuotientOddCount

/-! # Tests for the odd ceiling-quotient asymptotics -/

open Filter Topology MetaMathlibExt

-- The ceilings at 9 are 9, 5, 3, 3, 2, 2, 2, 2, 1, so the odd proportion is 5/9.
-- An independent enclosure of log 2 puts its predicted proportion strictly between 3/10 and 1/3.
example : (ceilQuotientOddCount 9 : ℝ) / 9 = 5 / 9 ∧
    (3 : ℝ) / 10 < 1 - Real.log 2 ∧ 1 - Real.log 2 < 1 / 3 := by
  rw [ceilQuotientOddCount_nine]
  refine ⟨by norm_num, ?_, ?_⟩
  · linarith [Real.log_two_lt_d9]
  · linarith [Real.log_two_gt_d9]

-- At 9 the actual count is between two and three above its predicted value,
-- so the absolute discrepancy is smaller than √9.
example : 2 < |(ceilQuotientOddCount 9 : ℝ) - (1 - Real.log 2) * 9| ∧
    |(ceilQuotientOddCount 9 : ℝ) - (1 - Real.log 2) * 9| < Real.sqrt 9 := by
  have hsqrt : Real.sqrt 9 = 3 := by
    calc
      Real.sqrt 9 = Real.sqrt ((3 : ℝ) ^ 2) := by norm_num
      _ = 3 := Real.sqrt_sq (by norm_num)
  rw [ceilQuotientOddCount_nine, hsqrt]
  norm_num only [Nat.cast_ofNat]
  have hlo : 2 < (5 : ℝ) - (1 - Real.log 2) * 9 := by linarith [Real.log_two_gt_d9]
  rw [abs_of_pos (by linarith)]
  exact ⟨hlo, by linarith [Real.log_two_lt_d9]⟩

example : Tendsto (fun n : ℕ => (ceilQuotientOddCount n : ℝ) / n) atTop
    (𝓝 (1 - Real.log 2)) :=
  ceilQuotientOddCount_asymptotic.2
