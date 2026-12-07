/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountFiveHundredSeventySixMulAddTwentyFour

/-!
# Tests for overcubic partition triples of `576n+24` modulo eight

The cases `n = 1` and `n = 2` give residue four from the positive and negative pentagonal
indices. The case `n = 3` is a gap in Euler's series and gives divisibility by eight.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar,
*Divisibility Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80,
Theorem 6, eq. (25), case `α = 0`.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OvercubicPartitionTriplesOvercubicTripleCountFiveHundredSeventySixMulAddTwentyFour

example : overcubicTripleCount 600 ≡ 4 [ZMOD 8] := by
  have h := overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour 1
  rw [qEulerProduct_one, coeff_pentagonalSeries_one] at h
  exact h.trans (show (4 : ℤ) * -1 ≡ 4 [ZMOD 8] by decide)

example : overcubicTripleCount 1176 ≡ 4 [ZMOD 8] := by
  have h := overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour 2
  rw [qEulerProduct_one, coeff_pentagonalSeries_two] at h
  exact h.trans (show (4 : ℤ) * -1 ≡ 4 [ZMOD 8] by decide)

example : (8 : ℤ) ∣ overcubicTripleCount 1752 := by
  have h : overcubicTripleCount 1752 ≡ 0 [ZMOD 8] := by
    simpa [qEulerProduct_one, coeff_pentagonalSeries_three] using
      overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour 3
  exact Int.modEq_zero_iff_dvd.mp h

end OvercubicPartitionTriplesOvercubicTripleCountFiveHundredSeventySixMulAddTwentyFour
end MathlibExtTest.Combinatorics.Enumerative.Partition
