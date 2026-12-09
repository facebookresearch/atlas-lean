/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OverpartitionsOddPartsOverpartitionOddEqSumPartsNotTwoModFourTriangular

/-!
# Tests for the odd overpartition triangular sum

The zero case and positive triangular and nontriangular inputs check the finite sum and its
filter. The identity also transfers the known parity of the triangular sum to odd overpartitions.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 11.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.OverpartitionsOddPartsOverpartitionOddEqSumPartsNotTwoModFourTriangular

open MetaMathlibExt

example : overpartitionOddPartsCount 0 = partsNotTwoModFourCount 0 := by
  have h := overpartitionOdd_eq_sum_partsNotTwoModFour_triangular 0
  norm_num [Finset.sum_range_succ, Finset.sum_filter] at h
  exact h

example : overpartitionOddPartsCount 6 = partsNotTwoModFourCount 6 +
    partsNotTwoModFourCount 5 + partsNotTwoModFourCount 3 + partsNotTwoModFourCount 0 := by
  have h := overpartitionOdd_eq_sum_partsNotTwoModFour_triangular 6
  have hs : (Finset.range (6 + 1)).filter (fun k => k * (k + 1) / 2 ≤ 6) =
      {0, 1, 2, 3} := by decide
  rw [hs] at h
  norm_num [Finset.sum_insert] at h
  simpa only [Nat.add_assoc] using h

example : overpartitionOddPartsCount 5 = partsNotTwoModFourCount 5 +
    partsNotTwoModFourCount 4 + partsNotTwoModFourCount 2 := by
  have h := overpartitionOdd_eq_sum_partsNotTwoModFour_triangular 5
  have hs : (Finset.range (5 + 1)).filter (fun k => k * (k + 1) / 2 ≤ 5) =
      {0, 1, 2} := by decide
  rw [hs] at h
  norm_num [Finset.sum_insert] at h
  simpa only [Nat.add_assoc] using h

example (n : ℕ) (hn : 0 < n) : Even (overpartitionOddPartsCount n) := by
  rw [overpartitionOdd_eq_sum_partsNotTwoModFour_triangular]
  exact partsNotTwoModFour_triangular_sum_even n hn

end MathlibExtTest.Combinatorics.Enumerative.OverpartitionsOddPartsOverpartitionOddEqSumPartsNotTwoModFourTriangular
