/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.BoundedSubsetSumsComputations
import MathlibExt.Combinatorics.Additive.BoundedSubsetSumsMixedSign

open MetaMathlibExt

-- The singletons give -1, 1, 2; the pairs give 0, 1, 3.
example : boundedSubsetSums 1 1 ({-1, 1, 2} : Finset ℤ) = {-1, 0, 1, 2, 3} := by
  rw [boundedSubsetSums_one_one_neg_one_one_two]

-- The paper's second case gives 5. The explicit sums verify both the bound and its attainment.
example : mixedSignSubsetSumBound 1 2 1 1 ≤
    (boundedSubsetSums 1 1 ({-1, 1, 2} : Finset ℤ)).card := by
  rw [mixedSignSubsetSumBound_one_two_one_one, boundedSubsetSums_one_one_neg_one_one_two]
  decide

example : ∃ A : Finset ℤ, 0 ∉ A ∧ (A.filter (· < 0)).card = 1 ∧ (A.filter (0 < ·)).card = 2 ∧
    ((boundedSubsetSums 1 1 A).card : ℤ) = mixedSignSubsetSumBound 1 2 1 1 := by
  refine ⟨{-1, 1, 2}, by decide, by decide, by decide, ?_⟩
  rw [mixedSignSubsetSumBound_one_two_one_one, boundedSubsetSums_one_one_neg_one_one_two]
  decide

-- A client can bound a different set without enumerating its sums.
example : 5 ≤ ((boundedSubsetSums 1 1 ({-2, 3, 8} : Finset ℤ)).card : ℤ) := by
  rw [← mixedSignSubsetSumBound_one_two_one_one]
  exact (card_boundedSubsetSums_ge_mixedSign 1 2 1 1
    (by decide) (by decide) (by decide) (by decide)).1 {-2, 3, 8}
    (by decide) (by decide) (by decide)

private def cutoffFixture : Finset ℤ := {-3, -2, -1, 1, 2, 3, 4}

-- The singleton and distinct-pair sums fill the interval from -3 + -2 to 3 + 4.
example : boundedSubsetSums 1 5 cutoffFixture = Finset.Icc (-5) 7 ∧
    (boundedSubsetSums 1 5 cutoffFixture).card = 13 := by
  rw [boundedSubsetSums_one_eq_union_offDiag _ _ (by decide)]
  decide

-- The upper cutoff is 2; the two penalties are 3 and 1, leaving 10 + 6 + 1 - 3 - 1 = 13.
example : (13 : ℤ) ≤ (boundedSubsetSums 1 5 cutoffFixture).card := by
  have h := (card_boundedSubsetSums_ge_mixedSign 3 4 1 5
    (by decide) (by decide) (by decide) (by decide)).1 cutoffFixture
    (by decide) (by decide) (by decide)
  rw [mixedSignSubsetSumBound_eq_of_cutoff_lt 3 4 1 5
    (by decide) (by decide) (by decide) (by decide)] at h
  exact h
