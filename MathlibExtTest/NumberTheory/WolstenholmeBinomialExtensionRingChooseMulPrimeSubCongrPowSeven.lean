/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSeven

/-!
# Tests for the seventh-power binomial congruence

These tests check exact equality, a nonzero positive-index remainder, and a negative-index
remainder whose bound gains an additional valuation from the seventh binomial coefficient.
The lower-index-three client exercises the higher correction coefficients in the nonzero branch
and checks that the remainder has valuation exactly eight.

* Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial Coefficients*,
  INTEGERS 26 (2026), Article A32, Proposition 6.
-/

namespace MathlibExtTest.NumberTheory
namespace WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSeven

open MetaMathlibExt

private noncomputable def remainder (n : ℤ) (k : ℕ) : ℚ :=
    let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
    let b : ℕ → ℕ → ℚ := fun j i => ((j * 11).choose (i * 11) : ℚ)
    let N : ℚ := n
    let K : ℚ := k
    C (n * 11) (k * 11) - C n k -
      K * (N - K) / 2 * C n k *
        (-(2 * K ^ 4 - 4 * K ^ 3 * N + 11 * K ^ 2 * N ^ 2 - 9 * K * N ^ 3 + 6 * N ^ 4 -
              105 * K ^ 2 * N + 105 * K * N ^ 2 - 105 * N ^ 3 + 350 * K ^ 2 - 350 * N * K +
              700 * N ^ 2 - 2205 * N + 3248) / 360 +
          (6 - N) * (5 - N) * (4 - N) * (3 - N) / 24 * b 2 1 +
          (N - 2) * (6 - N) * (5 - N) * (4 - N) / 18 * b 3 1 +
          (6 - N) * (5 - N) * (2 * K ^ 2 - 2 * K * N + N ^ 2 - 3 * N + 4) / 24 * b 4 1 +
          (N - K - 1) * (K - 1) * (6 - N) * (5 - N) / 24 * b 4 2 +
          (4 - N) * (N - 6) * (3 * K ^ 2 - 3 * K * N + N ^ 2 - 2 * N + 3) / 60 * b 5 1 +
          (-N + K + 1) * (K - 1) * (N - 4) * (N - 6) / 60 * b 5 2 +
          (2 * K ^ 4 - 4 * K ^ 3 * N + 6 * K ^ 2 * N ^ 2 - 4 * K * N ^ 3 + N ^ 4 -
              30 * K ^ 2 * N + 30 * K * N ^ 2 - 10 * N ^ 3 + 70 * K ^ 2 - 70 * K * N +
              35 * N ^ 2 - 50 * N + 48) / 360 * b 6 1 +
          (N - K - 1) * (K - 1) * (2 * K ^ 2 - 2 * K * N + N ^ 2 - 5 * N + 12) / 360 * b 6 2 +
          (N - K - 1) * (N - K - 2) * (K - 1) * (K - 2) / 360 * b 6 3)

private theorem exact_equality :
    Ring.choose (6 : ℤ) 7 = 0 ∧ remainder 6 3 = 0 := by
  have h := ringChoose_mul_prime_sub_congr_pow_seven 11 3 6 (by decide) (by decide)
  have hz : Ring.choose (6 : ℤ) 7 = 0 := by
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, Ring.choose_natCast]
    norm_num
  refine ⟨hz, ?_⟩
  change remainder 6 3 = 0 ∨ _ at h
  exact h.resolve_right (fun hh => hh.1 (by simp only [hz, Int.cast_zero]))

private theorem positive_value : remainder 7 1 = 1414164512299 := by
  norm_num [remainder, Ring.choose_natCast, Nat.choose_eq_descFactorial_div_factorial,
    Ring.choose_one_right]
  decide +kernel

private theorem negative_value : remainder (-5) 1 = -89025386868110 := by
  dsimp only [remainder]
  rw [Ring.choose_neg, Ring.choose_one_right]
  norm_num [Ring.choose_natCast, Nat.choose_eq_descFactorial_div_factorial, Units.smul_def,
    Int.coe_negOnePow_natCast]
  decide +kernel

private theorem negative_middle_value :
    remainder (-5) 3 = -1052629838071862550289405 := by
  dsimp only [remainder]
  rw [Ring.choose_neg]
  norm_num [Ring.choose_natCast, Nat.choose_eq_descFactorial_div_factorial, Units.smul_def,
    Int.coe_negOnePow_natCast]
  decide +kernel

private theorem negative_extra_valuation :
    remainder (-5) 1 ≠ 0 ∧
      padicValRat 11 ((Ring.choose (-5 : ℤ) 7 : ℤ) : ℚ) = 1 ∧
      padicValRat 11 (remainder (-5) 1) = 8 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hunit (z : ℤ) (hz : ¬ (11 : ℤ) ∣ z) : padicValRat 11 (z : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hz, Nat.cast_zero]
  have h11 : padicValRat 11 (11 : ℚ) = 1 := padicValRat.self (by decide)
  have h30 : padicValRat 11 (-30 : ℚ) = 0 := hunit (-30) (by decide)
  have hu : padicValRat 11 (-415310 : ℚ) = 0 := hunit (-415310) (by decide)
  have hc : Ring.choose (-5 : ℤ) 7 = -330 := by decide +kernel
  rw [negative_value, hc, Int.cast_neg, Int.cast_ofNat,
    show (-330 : ℚ) = 11 * (-30) by norm_num,
    show (-89025386868110 : ℚ) = 11 ^ 8 * (-415310) by norm_num,
    padicValRat.mul (by norm_num : (11 : ℚ) ≠ 0) (by norm_num : (-30 : ℚ) ≠ 0),
    padicValRat.mul (by norm_num : (11 : ℚ) ^ 8 ≠ 0) (by norm_num : (-415310 : ℚ) ≠ 0),
    padicValRat.pow, h11, h30, hu]
  norm_num

private theorem negative_middle_valuation :
    padicValRat 11 (remainder (-5) 3) = 8 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h11 : padicValRat 11 (11 : ℚ) = 1 := padicValRat.self (by decide)
  have hu : padicValRat 11 (-4910595880895005 : ℚ) = 0 := by
    change padicValRat 11 ((-4910595880895005 : ℤ) : ℚ) = 0
    rw [padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd (by decide : ¬ (11 : ℤ) ∣ -4910595880895005),
      Nat.cast_zero]
  rw [negative_middle_value,
    show (-1052629838071862550289405 : ℚ) = 11 ^ 8 * (-4910595880895005) by norm_num,
    padicValRat.mul (by norm_num : (11 : ℚ) ^ 8 ≠ 0)
      (by norm_num : (-4910595880895005 : ℚ) ≠ 0),
    padicValRat.pow, h11, hu]
  norm_num

private theorem positive_client :
    7 ≤ padicValRat 11 (remainder 7 1) := by
  have h := ringChoose_mul_prime_sub_congr_pow_seven 11 1 7 (by decide) (by decide)
  change remainder 7 1 = 0 ∨
    (((Ring.choose (7 : ℤ) 7 : ℤ) : ℚ) ≠ 0 ∧
      7 + padicValRat 11 ((Ring.choose (7 : ℤ) 7 : ℤ) : ℚ) ≤
        padicValRat 11 (remainder 7 1)) at h
  have hn : remainder 7 1 ≠ 0 := by rw [positive_value]; norm_num
  have hc : ((Ring.choose (7 : ℤ) 7 : ℤ) : ℚ) = 1 := by decide +kernel
  simpa only [hc, padicValRat.one, add_zero] using (h.resolve_left hn).2

private theorem negative_client :
    8 ≤ padicValRat 11 (remainder (-5) 1) := by
  have h := ringChoose_mul_prime_sub_congr_pow_seven 11 1 (-5) (by decide) (by decide)
  change remainder (-5) 1 = 0 ∨
    (((Ring.choose (-5 : ℤ) 7 : ℤ) : ℚ) ≠ 0 ∧
      7 + padicValRat 11 ((Ring.choose (-5 : ℤ) 7 : ℤ) : ℚ) ≤
        padicValRat 11 (remainder (-5) 1)) at h
  simpa only [negative_extra_valuation.2.1, Int.reduceAdd] using
    (h.resolve_left negative_extra_valuation.1).2

private theorem negative_middle_client :
    8 ≤ padicValRat 11 (remainder (-5) 3) := by
  have h := ringChoose_mul_prime_sub_congr_pow_seven 11 3 (-5) (by decide) (by decide)
  change remainder (-5) 3 = 0 ∨
    (((Ring.choose (-5 : ℤ) 7 : ℤ) : ℚ) ≠ 0 ∧
      7 + padicValRat 11 ((Ring.choose (-5 : ℤ) 7 : ℤ) : ℚ) ≤
        padicValRat 11 (remainder (-5) 3)) at h
  have hn : remainder (-5) 3 ≠ 0 := by rw [negative_middle_value]; norm_num
  simpa only [negative_extra_valuation.2.1, Int.reduceAdd] using
    (h.resolve_left hn).2

end WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSeven
end MathlibExtTest.NumberTheory
