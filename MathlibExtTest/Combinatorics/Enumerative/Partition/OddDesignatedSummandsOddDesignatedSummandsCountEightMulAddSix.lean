/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountEightMulAddSix

/-!
# Tests for divisibility of odd designated-summand partition counts at `8n + 6`

The congruence gives divisibility by four at `14` and `22`, and for every index
whose remainder modulo eight is six.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Corollary 2
(`integers-2024-A16-cor-2`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OddDesignatedSummandsOddDesignatedSummandsCountEightMulAddSix

open MetaMathlibExt

example : 4 ∣ oddDesignatedSummandsCount 14 := by
  exact Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_eight_mul_add_six 1)

example : 4 ∣ oddDesignatedSummandsCount 22 := by
  exact Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_eight_mul_add_six 2)

example (m : ℕ) (hm : m % 8 = 6) : 4 ∣ oddDesignatedSummandsCount m := by
  have hi : 8 * (m / 8) + 6 = m := by omega
  simpa only [hi] using
    Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_eight_mul_add_six (m / 8))

end OddDesignatedSummandsOddDesignatedSummandsCountEightMulAddSix
end MathlibExtTest.Combinatorics.Enumerative.Partition
