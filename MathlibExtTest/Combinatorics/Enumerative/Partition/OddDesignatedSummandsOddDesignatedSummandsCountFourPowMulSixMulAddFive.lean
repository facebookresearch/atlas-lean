/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourPowMulSixMulAddFive

/-!
# Tests for the odd designated-summand congruence family

These examples give divisibility by four at indices 11, 44, and 176, exercising the
exponent-zero case and two positive exponents.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 8.
-/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourPowMulSixMulAddFive

example : (4 : ℤ) ∣ oddDesignatedSummandsCount 11 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using
    oddDesignatedSummandsCount_four_pow_mul_six_mul_add_five 0 1

example : (4 : ℤ) ∣ oddDesignatedSummandsCount 44 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using
    oddDesignatedSummandsCount_four_pow_mul_six_mul_add_five 1 1

example : (4 : ℤ) ∣ oddDesignatedSummandsCount 176 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using
    oddDesignatedSummandsCount_four_pow_mul_six_mul_add_five 2 1

end MathlibExtTest.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourPowMulSixMulAddFive
