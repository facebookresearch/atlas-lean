/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.MidpointMedian
import Mathlib.Tactic.NormNum

/-! # Odd, even, repeated, and empty sample medians -/

example : Multiset.midpointMedian (1 ::ₘ 9 ::ₘ 1 ::ₘ 0) = 1 := by
  rw [show (1 ::ₘ 9 ::ₘ 1 ::ₘ (0 : Multiset ℝ)) = 1 ::ₘ 1 ::ₘ 9 ::ₘ 0 by
    rw [Multiset.cons_swap (9 : ℝ) 1]]
  norm_num [Multiset.midpointMedian_eq_sorted, Multiset.sort_cons]

example : Multiset.midpointMedian (2 ::ₘ 8 ::ₘ 0) = 5 := by
  have he : (2 ::ₘ 8 ::ₘ (0 : Multiset ℝ)).sort (· ≤ ·) = [2, 8] := by
    rw [Multiset.sort_cons, Multiset.sort_cons] <;> norm_num
  rw [Multiset.midpointMedian_eq_sorted, he]
  norm_num

example : Multiset.midpointMedian 0 = 0 := by simp [Multiset.midpointMedian_eq_sorted]
