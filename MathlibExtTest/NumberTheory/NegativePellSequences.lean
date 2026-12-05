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

private theorem pell_two_at_three : negPellF 2 3 = 7 ∧ negPellG 2 3 = 5 := by
  have h := negPell_add 2 2 1
  norm_num [pell_two_at_two.1, pell_two_at_two.2, negPellF_two_one.1, negPellF_two_one.2] at h
  exact h

-- Even n = 2: the addition law gives (41, 29) at m + n = 5 and (1, 1) at m - n = 1.
-- The four parity-specific products are 42, 40, 30, and 28, respectively.
example : negPellF 2 (3 + 2) + negPellF 2 (3 - 2) = 2 * negPellF 2 3 * negPellF 2 2 ∧
    negPellF 2 (3 + 2) - negPellF 2 (3 - 2) = 2 * 2 * negPellG 2 3 * negPellG 2 2 ∧
    negPellG 2 (3 + 2) + negPellG 2 (3 - 2) = 2 * negPellG 2 3 * negPellF 2 2 ∧
    negPellG 2 (3 + 2) - negPellG 2 (3 - 2) = 2 * negPellF 2 3 * negPellG 2 2 := by
  have h := negPell_add 2 3 2
  norm_num [pell_two_at_three.1, pell_two_at_three.2, pell_two_at_two.1, pell_two_at_two.2] at h
  norm_num [h.1, h.2, negPellF_two_one.1, negPellF_two_one.2,
    pell_two_at_three.1, pell_two_at_three.2, pell_two_at_two.1, pell_two_at_two.2]

-- Odd n = 1: the coordinates at m + n = 3 are (7, 5), and at m - n = 1 are (1, 1).
-- The four parity-specific products are 8, 6, 6, and 4, respectively.
example : negPellF 2 (2 + 1) + negPellF 2 (2 - 1) = 2 * 2 * negPellG 2 2 * negPellG 2 1 ∧
    negPellF 2 (2 + 1) - negPellF 2 (2 - 1) = 2 * negPellF 2 2 * negPellF 2 1 ∧
    negPellG 2 (2 + 1) + negPellG 2 (2 - 1) = 2 * negPellF 2 2 * negPellG 2 1 ∧
    negPellG 2 (2 + 1) - negPellG 2 (2 - 1) = 2 * negPellG 2 2 * negPellF 2 1 := by
  norm_num [pell_two_at_three.1, pell_two_at_three.2, pell_two_at_two.1, pell_two_at_two.2,
    negPellF_two_one.1, negPellF_two_one.2]

-- The public theorem gives the same formulas at the even boundary n = 0.
example (m : ℕ) (hm : 0 < m) : negPellF 2 m + negPellF 2 m = 2 * negPellF 2 m := by
  have h := negPell_sum_difference_formulas 2 ⟨1, 1, by norm_num⟩ m 0 hm
  simpa only [Nat.add_zero, Nat.sub_zero, Nat.zero_mod, ite_true,
    (negPellF_zero_negPellG_zero 2).1, mul_one] using h.1

end MathlibExtTest.NumberTheory.NegativePellSequences
