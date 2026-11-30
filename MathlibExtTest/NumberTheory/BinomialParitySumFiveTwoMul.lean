/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialParitySumFive

open MetaMathlibExt

-- The empty expansion gives 1, and the single run in 11₂ gives 2.
example (S : ℕ → ℤ) :
    ((∑ k ∈ Finset.range 1, ((0 + 5 * k).choose (2 * k) * (0 : ℕ).choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform S 0 := by
  rw [runLengthTransform_zero]
  decide

example : ∑ k ∈ Finset.range 4, ((3 + 5 * k).choose (2 * k) * (3 : ℕ).choose k) % 2 = 2 := by
  decide

-- Only k = 0, 2, 8, 10 contribute at 1011₂, so the two runs give 4.
example (S : ℕ → ℤ) (h1 : S 1 = 2) (h2 : S 2 = 2) :
    ((∑ k ∈ Finset.range 12, ((11 + 5 * k).choose (2 * k) * (11 : ℕ).choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform S 11 := by
  rw [runLengthTransform_eleven, h1, h2]
  decide

-- The single run of length four in 1111₂ reaches the first recurrence value.
example : ∑ k ∈ Finset.range 16, ((15 + 5 * k).choose (2 * k) * (15 : ℕ).choose k) % 2 = 4 := by
  decide

example (S : ℕ → ℤ) (h0 : S 0 = 1) (h1 : S 1 = 2) (h2 : S 2 = 2) (h3 : S 3 = 3)
    (hrec : ∀ m, 4 ≤ m → S m = S (m - 1) + S (m - 2) - S (m - 3) + S (m - 4)) :
    ((∑ k ∈ Finset.range 12, ((11 + 5 * k).choose (2 * k) * (11 : ℕ).choose k) % 2 : ℕ) : ℤ) =
      4 := by
  rw [runLengthTransform_choose_add_five_mul_two_mul S h0 h1 h2 h3 hrec,
    runLengthTransform_eleven, h1, h2]
  decide

-- For the shifted lower argument, exactly k = 5 and k = 9 contribute at n = 15.
example : (Finset.range 16).filter (fun k =>
    ((15 + 5 * k).choose (2 * 15 + 2 * k) * (15 : ℕ).choose k) % 2 = 1) = {5, 9} := by
  decide

example (S : ℕ → ℤ) (h0 : S 0 = 1) (h1 : S 1 = 1) (h2 : S 2 = 1) (h3 : S 3 = 1)
    (hrec : ∀ m, 4 ≤ m → S m = S (m - 1) + S (m - 2) - S (m - 3) + S (m - 4)) :
    runLengthTransform S 15 = 2 := by
  have hsum : ((∑ k ∈ Finset.range 16,
      ((15 + 5 * k).choose (2 * 15 + 2 * k) * (15 : ℕ).choose k) % 2 : ℕ) : ℤ) = 2 := by
    decide
  have h := runLengthTransform_choose_add_five_mul_two_mul_add_two_mul S h0 h1 h2 h3 hrec 15
  exact h.symm.trans hsum
