/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CarlitzBetaClosedForms

namespace MathlibExtTest.Combinatorics.Enumerative.CarlitzTypeIffSumChoose

open Finset MetaMathlibExt

private noncomputable def bracketPowers (n : ℕ) (x : ℝ) : ℝ := qBracket 2 x ^ n

-- Compute both sides at n = 1 and x = 1 from the bracket values, not the characterization.
example : bracketPowers 1 1 = 1 ∧
    (∑ k ∈ range 2, ((1 : ℕ).choose k : ℝ) * bracketPowers k 0 *
      (2 : ℝ) ^ ((k : ℝ) * 1) * qBracket 2 1 ^ (1 - k)) = 1 := by
  norm_num [bracketPowers, sum_range_succ, qBracket_zero,
    qBracket_one (show (2 : ℝ) ≠ 1 by norm_num), Real.rpow_zero, Real.rpow_one]

example : ∀ n x, bracketPowers n x = ∑ k ∈ range (n + 1),
    (n.choose k : ℝ) * bracketPowers k 0 * (2 : ℝ) ^ ((k : ℝ) * x) * qBracket 2 x ^ (n - k) :=
  (isCarlitzType_iff_sum_choose 2 (by norm_num) (by norm_num) bracketPowers).1
    ⟨fun _ => 1, qBracket.isCarlitzTypeWith_pow (by norm_num)⟩

-- Only k = 0 survives in the expansion, so the converse supplies an associated sequence.
example : ∃ a, IsCarlitzTypeWith 2 bracketPowers a := by
  apply (isCarlitzType_iff_sum_choose 2 (by norm_num) (by norm_num) bracketPowers).2
  intro n x
  rw [sum_eq_single 0]
  · simp [bracketPowers]
  · intro k _ hk
    simp [bracketPowers, qBracket_zero, zero_pow hk]
  · simp

end MathlibExtTest.Combinatorics.Enumerative.CarlitzTypeIffSumChoose
