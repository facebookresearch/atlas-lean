/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SchreierCountBinomial

open Finset MetaMathlibExt

-- These counts come from enumerating the subsets, independently of the binomial formula.
private theorem small_counts : schreierCount 1 2 1 = 1 ∧ schreierCount 1 2 2 = 2 ∧
    schreierCount 1 2 3 = 3 ∧ schreierCount 1 2 4 = 5 := by
  simpa [show List.range 4 = [0, 1, 2, 3] by decide] using schreierCount_one_two_small.1

example : schreierCount 1 2 1 = 1 := small_counts.1

example : (∑ i ∈ Icc 1 ((1 + 1) * 2 / (1 + 2)),
    (1 - (1 * i + 2 - 1) / 2).choose (i - 1)) = 1 := by decide

example : schreierCount 1 2 4 = 5 := small_counts.2.2.2

example : (∑ i ∈ Icc 1 ((4 + 1) * 2 / (1 + 2)),
    (4 - (1 * i + 2 - 1) / 2).choose (i - 1)) = 5 := by decide

-- At the first recurrence index, both signs occur: 2 * 3 - 2 + 1 = 5.
example : (∑ i ∈ Icc 1 2, (-1 : ℤ) ^ (i + 1) * ((2 : ℕ).choose i : ℤ) *
    schreierCount 1 2 (4 - i)) + schreierCount 1 2 (4 - (1 + 2)) = 5 := by
  have h : Icc 1 (2 : ℕ) = {1, 2} := by decide
  simp [h, small_counts.1, small_counts.2.1, small_counts.2.2.1]

example : schreierCount 1 2 4 =
    ∑ i ∈ Icc 1 ((4 + 1) * 2 / (1 + 2)), (4 - (1 * i + 2 - 1) / 2).choose (i - 1) :=
  (schreierCount_formula_and_recurrence (p := 1) (q := 2) (by decide) (by decide)).1 4
