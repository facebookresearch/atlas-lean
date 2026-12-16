/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixtyFourMulAddFiftySix

/-!
# Tests for the odd designated-summand congruence modulo eight

Positive instances and the divisibility form of the congruence from James A. Sellers,
*New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular Partitions with
Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 12.
-/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OddDesignatedSummandsOddDesignatedSummandsCountSixtyFourMulAddFiftySix

example : oddDesignatedSummandsCount 120 ≡ 0 [ZMOD 8] :=
  oddDesignatedSummandsCount_sixtyFour_mul_add_fiftySix 1

example : oddDesignatedSummandsCount 184 ≡ 0 [ZMOD 8] :=
  oddDesignatedSummandsCount_sixtyFour_mul_add_fiftySix 2

example (n : ℕ) : (8 : ℤ) ∣ oddDesignatedSummandsCount (64 * n + 56) :=
  Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_sixtyFour_mul_add_fiftySix n)

end OddDesignatedSummandsOddDesignatedSummandsCountSixtyFourMulAddFiftySix
end MathlibExtTest.Combinatorics.Enumerative.Partition
