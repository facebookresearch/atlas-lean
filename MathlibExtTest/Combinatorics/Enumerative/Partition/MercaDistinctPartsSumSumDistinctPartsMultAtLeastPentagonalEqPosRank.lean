/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsMultAtLeastPentagonalEqPosRank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Tests for the pentagonal sum of `s_m` and positive rank

Concrete instances of `sumDistinctPartsMultAtLeast_pentagonal_eq_posRank` on non-degenerate
arguments: both sides have several nonzero terms.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsMultAtLeastPentagonalEqPosRank

-- `m = 1, n = 7`: pentagonal shifts `2, 7`, part sizes `0..7`.
example : ∑ j ∈ (Finset.Icc 1 7).filter (fun j => j * (3 * j + 1) / 2 ≤ 7),
      (-1 : ℤ) ^ (j + 1) *
        (MetaMathlibExt.sumDistinctPartsMultAtLeast 1 (7 - j * (3 * j + 1) / 2) : ℤ)
    = ∑ j ∈ (Finset.range (7 + 1)).filter (fun j => 1 * j ≤ 7),
        (j : ℤ) *
          ((Finset.univ.filter fun μ : Nat.Partition (7 - 1 * j) =>
            0 < MetaMathlibExt.dysonRank μ).card : ℤ) :=
  MetaMathlibExt.sumDistinctPartsMultAtLeast_pentagonal_eq_posRank 1 7 (by omega)

-- `m = 2, n = 8`: pentagonal shifts `2, 7`, part sizes `0..4`.
example : ∑ j ∈ (Finset.Icc 1 8).filter (fun j => j * (3 * j + 1) / 2 ≤ 8),
      (-1 : ℤ) ^ (j + 1) *
        (MetaMathlibExt.sumDistinctPartsMultAtLeast 2 (8 - j * (3 * j + 1) / 2) : ℤ)
    = ∑ j ∈ (Finset.range (8 + 1)).filter (fun j => 2 * j ≤ 8),
        (j : ℤ) *
          ((Finset.univ.filter fun μ : Nat.Partition (8 - 2 * j) =>
            0 < MetaMathlibExt.dysonRank μ).card : ℤ) :=
  MetaMathlibExt.sumDistinctPartsMultAtLeast_pentagonal_eq_posRank 2 8 (by omega)

end MathlibExtTest.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsMultAtLeastPentagonalEqPosRank
