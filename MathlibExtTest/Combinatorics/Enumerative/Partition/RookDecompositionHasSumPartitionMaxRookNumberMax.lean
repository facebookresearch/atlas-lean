/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RookDecompositionHasSumPartitionMaxRookNumberMax

/-!
# Tests for the largest max-rook generating function

These tests check the zero convention, a concrete staircase, convergence at a nonreal point,
and the sum at a positive real point in the open unit disk.

## References

* N. Guru Sharan, "Rook Decomposition of the Partition Function", *Journal of Integer
  Sequences* 29 (2026), Article 26.2.6 (arXiv:2507.20260), Theorem 1.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace RookDecompositionHasSumPartitionMaxRookNumberMax

open MetaMathlibExt

example : partitionMaxRookNumberMax 0 = 1 := partitionMaxRookNumberMax_zero

example : HasSum (fun n : ℕ => (partitionMaxRookNumberMax n : ℂ) * (0 : ℂ) ^ n) 1 := by
  simpa using hasSum_partitionMaxRookNumberMax 0 (by simp)

example : partitionMaxRookNumber (Nat.Partition.ofMultiset ({3, 2, 1} : Multiset ℕ)) = 3 := by
  decide +kernel

example : Summable (fun n : ℕ => (partitionMaxRookNumberMax n : ℂ) * (Complex.I / 2) ^ n) := by
  apply (hasSum_partitionMaxRookNumberMax (Complex.I / 2) ?_).summable
  norm_num [norm_div]

example :
    (∑' n : ℕ, (partitionMaxRookNumberMax n : ℂ) * (1 / 2 : ℂ) ^ n) =
      2 * (QPochhammer.qPochhammerInf (1 / 4) (1 / 4) (by norm_num [norm_div]) *
        QPochhammer.qPochhammerInf (-1 / 2) (1 / 2) (by norm_num [norm_div]) - 1 / 2) := by
  convert (hasSum_partitionMaxRookNumberMax (1 / 2) (by norm_num [norm_div])).tsum_eq using 1
  norm_num

end RookDecompositionHasSumPartitionMaxRookNumberMax
end MathlibExtTest.Combinatorics.Enumerative.Partition
