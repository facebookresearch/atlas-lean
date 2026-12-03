/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SchreierSparseCount

open scoped BigOperators
open MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted

-- Equal consecutive gaps and equality in the Schreier bound are both allowed.
example : IsSchreier {3, 4, 5} ∧ IsSparse {3, 4, 5} := by decide

example : ¬ IsSparse {3, 5, 6} := by decide

example : ¬ IsSchreier {2, 3, 4} := by decide

-- The singleton at the lower endpoint corresponds to the empty partition.
example : schreierSparseCount 1 = 1 := by
  rw [schreierSparseCount_eq 1 (by decide), partitionCount_eq_card]
  exact Fintype.card_unique (α := Nat.Partition 0)

-- The five partitions of four include repeated parts and parts of size one.
example : partitionCount 4 = 5 := by
  rw [← schreierSparseCount_eq 5 (by decide), schreierSparseCount_eq_card_filter]
  decide

-- The minimum of an `ℓ`-strong Schreier set is at least `ℓ |A| - ℓ + 1`.
example : IsStrongSchreier 1 {3, 4, 5} ∧ ¬ IsStrongSchreier 1 {2, 4, 5} := by decide

-- The first refined set of the source, `{2ℓ + 1, 2ℓ + 2, 2ℓ + 3}` for `ℓ = 1` and `n = 4`.
example : IsRefinedSchreier 4 1 {3, 4, 5} := by decide

-- The two largest gaps must be equal, and a refined set has at least three elements.
example : ¬ IsRefinedSchreier 5 0 {1, 3, 6} ∧ ¬ IsRefinedSchreier 2 0 {1, 3} := by decide

-- The partitions `3 + 1` and `2 + 2` of four match the sets `{1, 3, 5}` and `{3, 4, 5}`.
example : partitionMinPartExactCount 4 1 2 = 2 := by
  rw [partitionMinPartExactCount_eq_refined 4 0 2 (by decide) (by decide),
    refinedSchreierCardCount_eq_card_filter]
  decide

-- Both counts vanish when `n < k (ℓ + 1)`: four has no partition into two parts at least three.
example : partitionMinPartExactCount 4 3 2 = 0 := by
  rw [partitionMinPartExactCount_eq_refined 4 2 2 (by decide) (by decide),
    refinedSchreierCardCount_eq_card_filter]
  decide

-- At `n = ℓ + 1`, only the one-part partition contributes.
example : partitionMinPartCount 2 2 = 1 := by
  rw [partitionMinPartCount_eq_refined_add_one 2 1 (by decide), refinedSchreierCount_eq_card_filter]
  decide

-- For `ℓ = 0`, the four refined sets have cardinalities 3, 3, 4 and 5.
example : partitionMinPartCount 4 1 = 5 := by
  rw [partitionMinPartCount_eq_refined_add_one 4 0 (by decide), refinedSchreierCount_eq_card_filter]
  decide

-- Gaps 1 and 2 are allowed; gaps 1 and 1 are not.
example : IsStronglySparse {3, 4, 6} := by
  simpa using (isStronglySparse_scanl_iff 3 (ds := [1, 2]) (by decide)).2 (by decide)

example : ¬IsStronglySparse {3, 4, 5} := by
  simpa using (isStronglySparse_scanl_iff 3 (ds := [1, 1]) (by decide)).not.2 (by decide)

-- At maximum 1 only {1} is possible, including for ℓ = 0. Its part set is empty.
example : stronglySparseStrongCount 1 0 = 1 :=
  stronglySparseStrongCount_eq_one 1 0 (by decide) (by decide)

example : partitionDistinctMinPartCount 0 2 = 1 := by
  rw [partitionDistinctMinPartCount_eq_card_powerset 0 1]
  decide

-- The partition 2 + 2 is excluded, but 2 + 3 and 5 are both allowed.
example : partitionDistinctMinPartCount 4 2 = 1 ∧ partitionDistinctMinPartCount 5 2 = 2 := by
  rw [partitionDistinctMinPartCount_eq_card_powerset 4 1,
    partitionDistinctMinPartCount_eq_card_powerset 5 1]
  decide

-- Client: {6}, the four pairs with minima 2 through 5, and {3, 4, 6}.
example : stronglySparseStrongCount 6 1 = 6 := by
  rw [stronglySparseStrongCount_eq_sum 6 1 (by decide)]
  simp_rw [partitionDistinctMinPartCount_eq_card_powerset]
  decide

-- The empty partition corresponds to the singleton at the smallest maximum.
example : (∑ i ∈ Finset.range 1, partitionMinPartCount i 3) = 1 := by
  rw [← sparseStrongCount_eq_sum (n := 1) (l := 2) (hn := by decide)]
  decide

-- At ℓ = 0 the consecutive set {1, 2, 3, 4} contributes three equal parts.
example : (∑ i ∈ Finset.range 4, partitionMinPartCount i 1) = 7 := by
  rw [← sparseStrongCount_eq_sum (n := 4) (l := 0) (hn := by decide)]
  decide

-- With ℓ = 2, {6} and the pairs with minima 3, 4 and 5 are exactly the four sets.
example : (∑ i ∈ Finset.range 6, partitionMinPartCount i 3) = 4 := by
  rw [← sparseStrongCount_eq_sum (n := 6) (l := 2) (hn := by decide)]
  decide
