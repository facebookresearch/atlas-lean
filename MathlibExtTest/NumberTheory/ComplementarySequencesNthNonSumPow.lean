/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ComplementarySequencesNthNonSumPow

open MetaMathlibExt

private def sumSquares (j : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 j, i ^ 2

-- The sums of squares start 1, 5, 14, so the first nine misses are
-- 2, 3, 4, 6, 7, 8, 9, 10, 11. Check using the finite count, not the root formula.
example : nthNonValue sumSquares 1 = 2 ∧ nthNonValue sumSquares 3 = 4 ∧
    nthNonValue sumSquares 4 = 6 ∧ nthNonValue sumSquares 9 = 11 := by
  have hgap (j : ℕ) (_ : 1 ≤ j) : sumSquares j + j ≤ sumSquares (j + 1) := by
    rw [sumSquares, sumSquares, Finset.sum_Icc_succ_top (by omega)]
    exact Nat.add_le_add_left (Nat.le_succ j |>.trans (by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos j))) _
  have h := nthNonValue_eq_one_step sumSquares (by decide) hgap
  exact ⟨(h 1 (by decide)).trans (by decide), (h 3 (by decide)).trans (by decide),
    (h 4 (by decide)).trans (by decide), (h 9 (by decide)).trans (by decide)⟩

-- Exercise equality at the cutoff, the other branch, and an exact cube root (3 * 9 = 3 ^ 3).
example : nthNonValue sumSquares 3 = 4 ∧ nthNonValue sumSquares 4 = 6 ∧
    nthNonValue sumSquares 9 = 11 := by
  have h := nthNonValue_sumPow 2 (by decide)
  exact ⟨(h 3 (by decide)).trans (by decide), (h 4 (by decide)).trans (by decide),
    (h 9 (by decide)).trans (by decide)⟩
