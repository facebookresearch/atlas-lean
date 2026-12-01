/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RookThreeFormula

/-! # Tests for the three residue classes of the max-rook partition count -/

open MetaMathlibExt

-- From the generating-function coefficients, check the first advanced index in each class.
-- The three differences from sizes 10, 11 and 12 are 31, 35 and 39, respectively.
example : (maxRookPartitionCount 3 13 : ℤ) = 54 ∧ (maxRookPartitionCount 3 14 : ℤ) = 67 ∧
    (maxRookPartitionCount 3 15 : ℤ) = 82 := by
  obtain ⟨h10, h11, h12⟩ := maxRookPartitionCount_three_initial
  have h13 := maxRookPartitionCount_three_add_three 10 (by decide)
  have h14 := maxRookPartitionCount_three_add_three 11 (by decide)
  have h15 := maxRookPartitionCount_three_add_three 12 (by decide)
  change (maxRookPartitionCount 3 13 : ℤ) - maxRookPartitionCount 3 10 = 31 at h13
  change (maxRookPartitionCount 3 14 : ℤ) - maxRookPartitionCount 3 11 = 35 at h14
  change (maxRookPartitionCount 3 15 : ℤ) - maxRookPartitionCount 3 12 = 39 at h15
  omega

-- A client of the closed form can compute one count per residue class at a larger size.
example : (maxRookPartitionCount 3 18 : ℤ) = 133 ∧ (maxRookPartitionCount 3 19 : ℤ) = 152 ∧
    (maxRookPartitionCount 3 20 : ℤ) = 173 := by
  have h18 := maxRookPartitionCount_three_formula 6 0 (by decide)
  have h19 := maxRookPartitionCount_three_formula 6 1 (by decide)
  have h20 := maxRookPartitionCount_three_formula 6 2 (by decide)
  exact ⟨h18, h19, h20⟩
