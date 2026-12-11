/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourDissectionModFour

/-!
# Concrete four-dissection congruences

The first congruence gives `PD₂(4) ≡ 1 (mod 4)`; the second gives `PD₂(10) ≡ 2 (mod 4)`.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 6.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OddDesignatedSummandsOddDesignatedSummandsCountFourDissectionModFour

local notation "𝔣" => qEulerProduct

example : oddDesignatedSummandsCount 4 ≡ 1 [ZMOD 4] := by
  have h := (oddDesignatedSummandsCount_four_dissection_mod_four 1).1
  have h₂ : coeff 1 (𝔣 2) = 0 := by
    rw [qEulerProduct_eq_expand 2 two_ne_zero, coeff_expand_of_not_dvd _ _ _ (by decide)]
  have h₆ : coeff 1 (𝔣 6) = 0 := by
    rw [qEulerProduct_eq_expand 6 (by decide), coeff_expand_of_not_dvd _ _ _ (by decide)]
  simpa [coeff_one_mul, coeff_one_pow, h₂, h₆, coeff_mk, mul_assoc,
    coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (k := 6) (by decide),
    constantCoeff_qEulerProduct (k := 12) (by decide)] using h

example : oddDesignatedSummandsCount 10 ≡ 2 [ZMOD 4] := by
  have h := (oddDesignatedSummandsCount_four_dissection_mod_four 2).2
  have h₃ : coeff 1 (𝔣 3) = 0 := by
    rw [qEulerProduct_eq_expand 3 (by decide), coeff_expand_of_not_dvd _ _ _ (by decide)]
  have he : 2 * 𝔣 2 ^ 3 * 𝔣 6 = expand 2 two_ne_zero (2 * 𝔣 1 ^ 3 * 𝔣 3) := by
    simp (disch := decide) only [map_mul, map_pow, map_ofNat, expand_qEulerProduct,
      Nat.reduceMul]
  have hc : coeff 2 (2 * 𝔣 2 ^ 3 * 𝔣 6) = -6 := by
    rw [he]
    change coeff (2 * 1) (expand 2 two_ne_zero (2 * 𝔣 1 ^ 3 * 𝔣 3)) = -6
    rw [coeff_expand_mul]
    have h₁ : coeff 1 (𝔣 1) = -1 := by
      rw [qEulerProduct_one, coeff_pentagonalSeries_one]
    simp [coeff_one_mul, coeff_one_pow, h₁, h₃,
      constantCoeff_qEulerProduct (k := 1) (by decide),
      constantCoeff_qEulerProduct (k := 3) (by decide)]
  simpa [hc, Int.ModEq] using h

end OddDesignatedSummandsOddDesignatedSummandsCountFourDissectionModFour
end MathlibExtTest.Combinatorics.Enumerative.Partition
