/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulModEight

/-!
# Tests of the internal congruence modulo eight

Repeated application of the internal congruence compares the counts at sixty-four and four.
At another positive index it gives divisibility by eight of the difference between the
counts at one hundred ninety-two and twelve.

## References

* James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
  Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 13.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulModEight

example : oddDesignatedSummandsCount 64 ≡ oddDesignatedSummandsCount 4 [ZMOD 8] :=
  (oddDesignatedSummandsCount_sixteen_mul_mod_eight 4).trans
    (oddDesignatedSummandsCount_sixteen_mul_mod_eight 1)

example : (8 : ℤ) ∣ oddDesignatedSummandsCount 192 - oddDesignatedSummandsCount 12 :=
  Int.modEq_iff_dvd.mp ((oddDesignatedSummandsCount_sixteen_mul_mod_eight 12).trans
    (oddDesignatedSummandsCount_sixteen_mul_mod_eight 3)).symm

end OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulModEight
end MathlibExtTest.Combinatorics.Enumerative.Partition
