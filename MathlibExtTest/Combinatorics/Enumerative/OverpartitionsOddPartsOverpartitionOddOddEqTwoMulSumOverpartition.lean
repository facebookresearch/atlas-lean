/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OverpartitionsOddPartsOverpartitionOddOddEqTwoMulSumOverpartition

/-!
# Tests for overpartitions of odd numbers into odd parts

Specializations at `n = 1`, `5`, and `13` exercise one, two, and three summands,
respectively, with every shifted argument positive.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 9.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace OverpartitionsOddPartsOverpartitionOddOddEqTwoMulSumOverpartition

open MetaMathlibExt

example : overpartitionOddPartsCount 3 = 2 * Nat.card (Nat.Overpartition 1) := by
  have hs : (Finset.range (1 + 1)).filter (fun k => 2 * k * (k + 1) ≤ 1) =
      {0} := by decide
  have h := overpartitionOdd_odd_eq_two_mul_sum_overpartition 1
  rw [hs] at h
  norm_num only [Finset.sum_singleton] at h
  exact h

example : overpartitionOddPartsCount 11 =
    2 * (Nat.card (Nat.Overpartition 5) + Nat.card (Nat.Overpartition 1)) := by
  have hs : (Finset.range (5 + 1)).filter (fun k => 2 * k * (k + 1) ≤ 5) =
      {0, 1} := by decide
  have h := overpartitionOdd_odd_eq_two_mul_sum_overpartition 5
  rw [hs] at h
  rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ {1}), Finset.sum_singleton] at h
  norm_num only at h
  exact h

example : overpartitionOddPartsCount 27 =
    2 * (Nat.card (Nat.Overpartition 13) + Nat.card (Nat.Overpartition 9) +
      Nat.card (Nat.Overpartition 1)) := by
  have hs : (Finset.range (13 + 1)).filter (fun k => 2 * k * (k + 1) ≤ 13) =
      {0, 1, 2} := by decide
  have h := overpartitionOdd_odd_eq_two_mul_sum_overpartition 13
  rw [hs] at h
  rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ {1, 2}),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ {2}), Finset.sum_singleton] at h
  norm_num only at h
  simpa only [add_assoc] using h

end OverpartitionsOddPartsOverpartitionOddOddEqTwoMulSumOverpartition
end MathlibExtTest.Combinatorics.Enumerative
