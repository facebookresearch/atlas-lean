/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OverpartitionsOddPartsOverpartitionOddEqSumDistinctOddPartsTriangular

/-!
# Tests for the triangular convolution of odd-part overpartition counts

The examples cover an exact triangular endpoint, an interior value, the parity corollary
at positive degrees, and a partition with a repeated even part.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 6.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace OverpartitionsOddPartsOverpartitionOddEqSumDistinctOddPartsTriangular

open MetaMathlibExt

example : overpartitionOddPartsCount 3 =
    distinctOddPartsCount 3 + distinctOddPartsCount 2 + distinctOddPartsCount 0 := by
  have hindices : (Finset.range (3 + 1)).filter (fun k => k * (k + 1) / 2 ≤ 3) =
      {0, 1, 2} := by decide
  simpa [hindices, Finset.sum_insert, Finset.sum_singleton, add_assoc] using
    overpartitionOdd_eq_sum_distinctOddParts_triangular 3

example : overpartitionOddPartsCount 4 =
    distinctOddPartsCount 4 + distinctOddPartsCount 3 + distinctOddPartsCount 1 := by
  have hindices : (Finset.range (4 + 1)).filter (fun k => k * (k + 1) / 2 ≤ 4) =
      {0, 1, 2} := by decide
  simpa [hindices, Finset.sum_insert, Finset.sum_singleton, add_assoc] using
    overpartitionOdd_eq_sum_distinctOddParts_triangular 4

example (n : ℕ) (hn : 0 < n) : Even (overpartitionOddPartsCount n) := by
  rw [overpartitionOdd_eq_sum_distinctOddParts_triangular]
  exact distinctOddParts_triangular_sum_even n hn

private def repeatedEvenPartition : Nat.Partition 4 where
  parts := {2, 2}
  parts_pos := by
    intro i hi
    have : i = 2 := by simpa using hi
    omega
  parts_sum := by decide

example : repeatedEvenPartition.parts.count 2 = 2 ∧
    repeatedEvenPartition ∈ (Finset.univ : Finset (Nat.Partition 4)).filter
      (fun p => ∀ i ∈ p.parts, Odd i → p.parts.count i = 1) := by
  constructor
  · decide
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by decide⟩

end OverpartitionsOddPartsOverpartitionOddEqSumDistinctOddPartsTriangular
end MathlibExtTest.Combinatorics.Enumerative
