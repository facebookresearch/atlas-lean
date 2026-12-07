/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsNegOnePowMulSigmaOddEqSumNColorOddPartsDiff

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsNegOnePowMulSigmaOddEqSumNColorOddPartsDiff

open MetaMathlibExt

-- At m = 1 the single odd partition 1_1 contributes one part with odd count,
-- and the empty distinct partition contributes one; the left side is 1.
example : (-1 : ℤ) ^ (1 + 1) * sigmaOdd 1 = 1 := by
  have h := neg_one_pow_mul_sigmaOdd_eq_sum_nColor_oddPartsDiff 1 (by decide)
  rw [h]
  decide +kernel

-- At m = 2 (even) the left side is -1: sigmaOdd 2 = 1 and (-1)^3 = -1.
-- The right side sums k = 1, 2 over odd-part totals against distinct odd counts.
example : (-1 : ℤ) ^ (2 + 1) * sigmaOdd 2 = -1 := by
  have h := neg_one_pow_mul_sigmaOdd_eq_sum_nColor_oddPartsDiff 2 (by decide)
  rw [h]
  decide +kernel

-- At m = 3 (odd) the left side is 4: sigmaOdd 3 = 1 + 3 and (-1)^4 = 1.
example : (-1 : ℤ) ^ (3 + 1) * sigmaOdd 3 = 4 := by
  have h := neg_one_pow_mul_sigmaOdd_eq_sum_nColor_oddPartsDiff 3 (by decide)
  rw [h]
  decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsNegOnePowMulSigmaOddEqSumNColorOddPartsDiff
