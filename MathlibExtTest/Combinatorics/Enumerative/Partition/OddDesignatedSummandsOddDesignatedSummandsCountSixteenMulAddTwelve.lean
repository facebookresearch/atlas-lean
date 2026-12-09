/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddTwelve

/-!
# Tests for divisibility by four of odd designated-summand counts

Derive integer divisibility and apply the congruence at the positive indices `28` and `44`.

Statements from James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for
2-Regular Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddTwelve

open MetaMathlibExt

example (n : ℕ) : (4 : ℤ) ∣ oddDesignatedSummandsCount (16 * n + 12) :=
  Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_sixteen_mul_add_twelve n)

example : oddDesignatedSummandsCount 28 ≡ 0 [ZMOD 4] :=
  oddDesignatedSummandsCount_sixteen_mul_add_twelve 1

example : (4 : ℤ) ∣ oddDesignatedSummandsCount 44 :=
  Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_sixteen_mul_add_twelve 2)

end OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddTwelve
end MathlibExtTest.Combinatorics.Enumerative.Partition
