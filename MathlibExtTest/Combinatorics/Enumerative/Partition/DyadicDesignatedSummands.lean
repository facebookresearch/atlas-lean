/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.DyadicDesignatedSummands
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModFour

/-! # Dyadic indices with different odd parts

At every exponent the indices `7 * 2 ^ a` and `2 ^ a` have equally many trailing binary
zeros. The former has count divisible by eight; the latter does not even have count
divisible by four.
-/

namespace MetaMathlibExt.DyadicDesignatedTest

example (a : ℕ) : 8 ∣ oddDesignatedSummandsCount (7 * 2 ^ a) ∧
    ¬ 4 ∣ oddDesignatedSummandsCount (2 ^ a) := by
  constructor
  · apply Int.modEq_zero_iff_dvd.mp
    simpa only [Nat.mul_zero, Nat.zero_add, Nat.mul_comm] using
      oddDesignatedSummandsCount_two_pow_mul_eight_mul_add_seven a 0
  · induction a using Nat.twoStepInduction with
    | zero => rw [pow_zero, oddDesignatedSummandsCount_one]; decide
    | one => rw [pow_one, oddDesignatedSummandsCount_two]; decide
    | more k ih _ =>
      have h := oddDesignatedSummandsCount_four_mul_mod_four (2 ^ k)
      rw [show 2 ^ (k + 2) = 4 * 2 ^ k by ring]
      intro hd
      exact ih (Int.modEq_zero_iff_dvd.mp (h.symm.trans (Int.modEq_zero_iff_dvd.mpr hd)))

end MetaMathlibExt.DyadicDesignatedTest
