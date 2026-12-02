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

/-! # Scaling, positivity and the counting criterion -/

/-- Scaling `{2, 8}` by `3` scales its median `5` to `15`. -/
example : Multiset.midpointMedian ((2 ::ₘ 8 ::ₘ 0).map ((3 : ℝ) * ·)) = 15 := by
  have he : (2 ::ₘ 8 ::ₘ (0 : Multiset ℝ)).sort (· ≤ ·) = [2, 8] := by
    rw [Multiset.sort_cons, Multiset.sort_cons] <;> norm_num
  rw [Multiset.midpointMedian_map_mul (by norm_num), Multiset.midpointMedian_eq_sorted, he]
  norm_num

/-- Scaling by `0` sends every median, the empty sample's included, to `0`. -/
example (s : Multiset ℝ) : Multiset.midpointMedian (s.map ((0 : ℝ) * ·)) = 0 := by
  rw [Multiset.midpointMedian_map_mul le_rfl, zero_mul]

/-- A nonempty sample of positive values has a positive median. -/
example : 0 < Multiset.midpointMedian (2 ::ₘ 8 ::ₘ (0 : Multiset ℝ)) :=
  Multiset.midpointMedian_pos (by simp) (by norm_num)

/-- In `{1, 9, 1}` no value is at most `0` and two of the three are at most `1`, so the
median lies in `(0, 1]`. -/
example : Multiset.midpointMedian (1 ::ₘ 9 ::ₘ 1 ::ₘ (0 : Multiset ℝ)) ∈ Set.Ioc 0 1 :=
  Multiset.midpointMedian_mem_Ioc (by norm_num [Multiset.filter_cons, Multiset.filter_singleton])
    (by norm_num [Multiset.filter_cons, Multiset.filter_singleton])
