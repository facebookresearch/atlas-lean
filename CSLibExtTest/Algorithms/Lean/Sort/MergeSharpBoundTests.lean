/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Sort.MergeSharpBound
meta import CSLibExt.Algorithms.Lean.Sort.MergeSharpBound

/-! # Concrete comparison counts for the existing query program -/

open Cslib.Query

private meta def ascending : {ι : Type} → LEQuery ℕ ι → ι
  | _, .le x y => decide (x ≤ y)

-- On distinct inputs this comparator can say "no" in both directions.
private meta def onlyEqual : {ι : Type} → LEQuery ℕ ι → ι
  | _, .le x y => x == y

#guard (mergeSort ([] : List ℕ)).countQueries ascending == 0
#guard (mergeSort [9]).countQueries ascending == 0
#guard (merge [0, 2, 4] [1, 3]).countQueries ascending == 4
#guard (merge [0, 2, 4] []).countQueries ascending == 0

-- Both halves attain their own bounds, including the longer left half at odd length.
#guard (mergeSort [0, 2, 1, 3]).countQueries ascending == 5
#guard (mergeSort [0, 4, 2, 1, 3]).countQueries ascending == 8
#guard (mergeSort [0, 4, 2, 1, 3]).countQueries onlyEqual == 5

example : mergeSortComparisonBound 0 = 0 := by decide
example : mergeSortComparisonBound 1 = 0 := by decide
example : mergeSortComparisonBound 4 = 5 := by decide
example : mergeSortComparisonBound 5 = 8 := by decide
