/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

namespace MetaMathlibExt

private def signedTriangularSum (n : ℕ) : ℤ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (j + 1) / 2 ≤ n),
    (-1 : ℤ) ^ ((j + 1) / 2) * (distinctEvenPartsCount (n - j * (j + 1) / 2) : ℤ)

private def degreeSixPartitions : List (List ℕ) :=
  [[6], [5, 1], [4, 2], [4, 1, 1], [3, 3], [3, 2, 1], [3, 1, 1, 1],
    [2, 2, 2], [2, 2, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]]

private def evenPartsDistinct (parts : List ℕ) : Bool :=
  parts.all fun p => p % 2 != 0 || parts.count p == 1

-- Independent small checks: count the empty partition and enumerate the partitions of six.
example : distinctEvenPartsCount 0 = 1 := by decide
example : (degreeSixPartitions.filter evenPartsDistinct).length = 9 := by decide

-- Degrees six and twelve are doubled triangular degrees; degree three is not.
example : signedTriangularSum 6 = 1 :=
  (distinctEvenParts_triangular_recurrence (n := 6)).trans (by decide)

example : signedTriangularSum 3 = 0 :=
  (distinctEvenParts_triangular_recurrence (n := 3)).trans (by decide)

example : signedTriangularSum 12 = 1 :=
  (distinctEvenParts_triangular_recurrence (n := 12)).trans (by decide)

end MetaMathlibExt
