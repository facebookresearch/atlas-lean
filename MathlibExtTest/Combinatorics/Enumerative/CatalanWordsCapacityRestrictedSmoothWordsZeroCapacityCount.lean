/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacityRestrictedSmoothWordsZeroCapacityCount

/-!
# Tests for zero-capacity restricted smooth words

Each case of `restrictedSmoothWords_zero_capacity_count` on a concrete length: the two
singleton values and the vanishing case for words ending in `1`, the power-of-two growth from
length four on, the singleton and the powers of two for words ending in `2`, and the three
regimes of the total count, including a non-degenerate length-five instance of each.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.CatalanWordsCapacityRestrictedSmoothWordsZeroCapacityCount

open MetaMathlibExt Polynomial

-- Ending in 1: the singleton at length one.
example : (restrictedSmoothCapacityDist 1 1).eval 0 = 1 := by
  simpa using (restrictedSmoothWords_zero_capacity_count 1 (by decide)).1

-- Ending in 1: no word of length two ends in 1.
example : (restrictedSmoothCapacityDist 2 1).eval 0 = 0 := by
  simpa using (restrictedSmoothWords_zero_capacity_count 2 (by decide)).1

-- Ending in 1: the singleton at length three.
example : (restrictedSmoothCapacityDist 3 1).eval 0 = 1 := by
  simpa using (restrictedSmoothWords_zero_capacity_count 3 (by decide)).1

-- Ending in 1: powers of two from length four on.
example : (restrictedSmoothCapacityDist 5 1).eval 0 = 2 := by
  simpa using (restrictedSmoothWords_zero_capacity_count 5 (by decide)).1

-- Ending in 2: the singleton at length two.
example : (restrictedSmoothCapacityDist 2 2).eval 0 = 1 := by
  simpa using (restrictedSmoothWords_zero_capacity_count 2 (by decide)).2.1 (by decide)

-- Ending in 2: powers of two from length three on.
example : (restrictedSmoothCapacityDist 5 2).eval 0 = 4 := by
  simpa using (restrictedSmoothWords_zero_capacity_count 5 (by decide)).2.1 (by decide)

-- Total: one word each at lengths one and two.
example : (capacityDist (restrictedSmoothWords 1)).eval 0 = 1 := by
  simpa using (restrictedSmoothWords_zero_capacity_count 1 (by decide)).2.2

example : (capacityDist (restrictedSmoothWords 2)).eval 0 = 1 := by
  simpa using (restrictedSmoothWords_zero_capacity_count 2 (by decide)).2.2

-- Total: three words at length three.
example : (capacityDist (restrictedSmoothWords 3)).eval 0 = 3 := by
  simpa using (restrictedSmoothWords_zero_capacity_count 3 (by decide)).2.2

-- Total: (n + 2) * 2 ^ (n - 4) from length four on.
example : (capacityDist (restrictedSmoothWords 5)).eval 0 = 14 := by
  simpa using (restrictedSmoothWords_zero_capacity_count 5 (by decide)).2.2

-- At length five, the words ending in 1 or 2 are those counted by the two powers of two.
example : (restrictedSmoothCapacityDist 5 1).eval 0 + (restrictedSmoothCapacityDist 5 2).eval 0 =
    2 ^ (5 - 4) + 2 ^ (5 - 3) := by
  have h := restrictedSmoothWords_zero_capacity_count 5 (by decide)
  simpa using congrArg₂ (· + ·) h.1 (h.2.1 (by decide))

end MathlibExtTest.Combinatorics.Enumerative.CatalanWordsCapacityRestrictedSmoothWordsZeroCapacityCount
