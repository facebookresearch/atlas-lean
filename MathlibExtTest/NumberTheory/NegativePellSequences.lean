/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NegativePellSequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the basic properties of the negative Pell sequences -/

namespace MathlibExtTest.NumberTheory.NegativePellSequences

open MetaMathlibExt

private theorem pell_two_at_two : negPellF 2 2 = 3 ∧ negPellG 2 2 = 2 := by
  have h := negPell_succ 2 1
  norm_num [negPellFund_two.1, negPellFund_two.2, negPellF_two_one.1, negPellF_two_one.2] at h
  exact h

-- The boundary at zero differs between the two coordinates.
example : negPellF 2 0 = negPellF 2 1 ∧ negPellF 2 1 < negPellF 2 2 ∧
    negPellG 2 0 < negPellG 2 1 ∧ negPellG 2 1 < negPellG 2 2 := by
  norm_num [negPellF_zero_negPellG_zero, negPellF_two_one.1, negPellF_two_one.2,
    pell_two_at_two.1, pell_two_at_two.2]

-- Check both signs of the norm independently of the theorem under test.
example : negPellF 2 1 ^ 2 - 2 * negPellG 2 1 ^ 2 = -1 ∧
    negPellF 2 2 ^ 2 - 2 * negPellG 2 2 ^ 2 = 1 := by
  norm_num [negPellF_two_one.1, negPellF_two_one.2, pell_two_at_two.1, pell_two_at_two.2]

-- Compare the coordinates from the recurrence with the sum and difference of conjugate powers.
example : (negPellF 2 2 : ℝ) = ((1 + √2) ^ 2 + (1 - √2) ^ 2) / 2 ∧
    (negPellG 2 2 : ℝ) = ((1 + √2) ^ 2 - (1 - √2) ^ 2) / (2 * √2) := by
  rw [pell_two_at_two.1, pell_two_at_two.2]
  have hs : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · apply (eq_div_iff two_ne_zero).2
    norm_num
    nlinarith [hs]
  · apply (eq_div_iff (show (2 * √(2 : ℝ)) ≠ 0 by positivity)).2
    push_cast
    ring

example : negPellF 2 1 < negPellF 2 3 := by
  have h := negPell_sequences_basic 2 (by norm_num) ⟨1, 1, by norm_num⟩
  exact h.2.2.1 (by decide) (by decide) (by decide)

end MathlibExtTest.NumberTheory.NegativePellSequences
