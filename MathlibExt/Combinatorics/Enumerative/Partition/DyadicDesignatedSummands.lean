/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsSevenModEight
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddFourteen
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountThirtyTwoMulAddTwentyEight
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixtyFourMulAddFiftySix
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulModEight

/-!
# A dyadic family for partitions into odd parts with designated summands

The first four exponents give the base cases. Starting at exponent two, the congruence
between the counts at `16m` and `4m` propagates each parity of the exponent separately.
-/

namespace MetaMathlibExt

/-- **$\mathrm{PD}_2(2^\alpha (8n + 7))$ is divisible by 8.** Write $\mathrm{PD}_2(m)$ for the
number of partitions of $m$ with designated summands in which every part is odd. For all natural
numbers $\alpha$ and $n$, $\mathrm{PD}_2(2^\alpha (8n + 7)) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 2
(`integers-2024-A16-thm-2`). -/
public theorem oddDesignatedSummandsCount_two_pow_mul_eight_mul_add_seven (α n : ℕ) :
    oddDesignatedSummandsCount (2 ^ α * (8 * n + 7)) ≡ 0 [ZMOD 8] := by
  have propagate (k : ℕ) :
      oddDesignatedSummandsCount (2 ^ (k + 2) * (8 * n + 7)) ≡ 0 [ZMOD 8] := by
    induction k using Nat.twoStepInduction with
    | zero => simpa only [show 2 ^ (0 + 2) * (8 * n + 7) = 32 * n + 28 by ring] using
        oddDesignatedSummandsCount_thirtyTwo_mul_add_twentyEight n
    | one => simpa only [show 2 ^ (1 + 2) * (8 * n + 7) = 64 * n + 56 by ring] using
        oddDesignatedSummandsCount_sixtyFour_mul_add_fiftySix n
    | more k ih _ =>
      have h := oddDesignatedSummandsCount_sixteen_mul_mod_eight (2 ^ k * (8 * n + 7))
      rw [show 2 ^ (k + 2) * (8 * n + 7) = 4 * (2 ^ k * (8 * n + 7)) by ring] at ih
      rw [show 2 ^ (k + 2 + 2) * (8 * n + 7) = 16 * (2 ^ k * (8 * n + 7)) by ring]
      exact h.trans ih
  rcases α with _ | (_ | k)
  · simpa using oddDesignatedSummandsCount_eight_mul_add_seven n
  · simpa only [Nat.zero_add, pow_one, show 2 * (8 * n + 7) = 16 * n + 14 by ring] using
      oddDesignatedSummandsCount_sixteen_mul_add_fourteen n
  · exact propagate k

end MetaMathlibExt
