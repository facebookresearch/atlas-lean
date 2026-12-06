/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBlockCountRecurrence

/-! # Tests for the Zeckendorf block-sum recurrence and generating function -/

open MetaMathlibExt

-- At the last small index, the coefficient on the length-zero count is e₂, not 1 + e₂.
example : lStarBlockSumCount [2, 3] 2 =
    2 * lStarBlockSumCount [2, 3] 1 + 3 * lStarBlockSumCount [2, 3] 0 := by
  have h := (lStarBlockSumCount_recurrence [2, 3] (by decide) (by decide)).1 2
    (by decide) (by decide)
  have hI : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hI] at h
  simpa [Finset.sum_insert] using h

-- At the first large index, the extra periodic term changes that coefficient to 1 + e₂.
example : lStarBlockSumCount [2, 3] 3 =
    2 * lStarBlockSumCount [2, 3] 2 + 4 * lStarBlockSumCount [2, 3] 1 := by
  have h := (lStarBlockSumCount_recurrence [2, 3] (by decide) (by decide)).2 3 (by decide)
  have hI : (Finset.Ico 1 [2, 3].length : Finset ℕ) = {1} := by decide
  rw [hI] at h
  simpa using h

private theorem short_counts :
    lStarBlockSumCount [2, 3] 0 = 1 ∧ lStarBlockSumCount [2, 3] 1 = 2 ∧
      lStarBlockSumCount [2, 3] 2 = 7 ∧ lStarBlockSumCount [2, 3] 3 = 22 := by
  have h0 := lStarBlockSumCount_zero [2, 3]
  have h := lStarBlockSumCount_recurrence [2, 3] (by decide) (by decide)
  have h1 : lStarBlockSumCount [2, 3] 1 = 2 := by
    have h' := h.1 1 (by decide) (by decide)
    have hI : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
    simpa [hI, h0] using h'
  have h2 : lStarBlockSumCount [2, 3] 2 = 7 := by
    have h' := h.1 2 (by decide) (by decide)
    have hI : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    simpa [hI, h0, h1, Finset.sum_insert] using h'
  have h3 : lStarBlockSumCount [2, 3] 3 = 22 := by
    have h' := h.2 3 (by decide)
    have hI : (Finset.Ico 1 [2, 3].length : Finset ℕ) = {1} := by decide
    simpa [hI, h1, h2] using h'
  exact ⟨h0, h1, h2, h3⟩

-- Independent coefficient check for (1 - 2x - 4x²) ∑ Cₙxⁿ at and after the transition.
example :
    (lStarBlockSumCount [2, 3] 2 : ℤ) - 2 * (lStarBlockSumCount [2, 3] 1 : ℤ) -
        4 * (lStarBlockSumCount [2, 3] 0 : ℤ) = -1 ∧
    (lStarBlockSumCount [2, 3] 3 : ℤ) - 2 * (lStarBlockSumCount [2, 3] 2 : ℤ) -
        4 * (lStarBlockSumCount [2, 3] 1 : ℤ) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := short_counts
  norm_num [h0, h1, h2, h3]

-- At zero, all terms but the empty-word count vanish, independently of the rational formula.
example : HasSum (fun n => (lStarBlockSumCount [2, 3] n : ℝ) * 0 ^ n) 1 := by
  apply (hasSum_ite_eq 0 (1 : ℝ)).congr_fun
  intro n
  cases n <;> simp [lStarBlockSumCount_zero]

-- A client can evaluate the rational form at a negative argument in the interval.
example : ∃ x : ℝ, x < 0 ∧ HasSum (fun n => (lStarBlockSumCount [2, 3] n : ℝ) * x ^ n)
    ((1 - x ^ 2) / (1 - 2 * x - 4 * x ^ 2)) := by
  obtain ⟨r, hr, hs⟩ := hasSum_lStarBlockSumCount [2, 3] (by decide) (by decide)
  refine ⟨-r / 2, by linarith, ?_⟩
  have hI : (Finset.Ico 1 [2, 3].length : Finset ℕ) = {1} := by decide
  have hx : -r / 2 ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
  have h := hs (-r / 2) hx
  norm_num [hI, List.getD, pow_one] at h ⊢
  exact h
