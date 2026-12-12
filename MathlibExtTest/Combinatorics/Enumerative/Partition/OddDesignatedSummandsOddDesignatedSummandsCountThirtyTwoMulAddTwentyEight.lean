/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountThirtyTwoMulAddTwentyEight

/-!
# Tests for the odd designated-summand congruence at `32n + 28`

The positive parameter `n = 1` gives the congruence and divisibility at index `60`.

## Reference

James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 11.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OddDesignatedSummandsOddDesignatedSummandsCountThirtyTwoMulAddTwentyEight

open MetaMathlibExt

example : oddDesignatedSummandsCount 60 ≡ 0 [ZMOD 8] := by
  simpa only [Nat.reduceMul, Nat.reduceAdd] using
    oddDesignatedSummandsCount_thirtyTwo_mul_add_twentyEight 1

example : (8 : ℤ) ∣ oddDesignatedSummandsCount 60 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa only [Nat.reduceMul, Nat.reduceAdd] using
    oddDesignatedSummandsCount_thirtyTwo_mul_add_twentyEight 1

end OddDesignatedSummandsOddDesignatedSummandsCountThirtyTwoMulAddTwentyEight
end MathlibExtTest.Combinatorics.Enumerative.Partition
