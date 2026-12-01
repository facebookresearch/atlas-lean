/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersBasePDigitPeriod
import Mathlib.Tactic.NormNum

/-!
# Tests for periods and delays of base-`p` digits

Compute the first two copies of the alternating base-5 block of `2/3` and the relevant
scaled denominators. For the binary expansion of `4`, prove directly that every digit after
index `k = -2` agrees with the next and compute the mismatch at `k = -2`.
-/

namespace MathlibExtTest.NumberTheory.HigherANumbersBasePDigitPeriod

open MetaMathlibExt

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

example : basePDigit 5 (2 / 3) (-1) = 3 ∧ basePDigit 5 (2 / 3) (-2) = 1 ∧
    basePDigit 5 (2 / 3) (-3) = 3 ∧ basePDigit 5 (2 / 3) (-4) = 1 := by
  simp only [basePDigit_neg_eq_floor_emod]
  decide +kernel

-- Independently check both sides of the floor characterization, at a matching and a
-- mismatching pair of positions. The mismatching pair rules out a period of one.
example : basePDigit 5 (2 / 3) (-3) = basePDigit 5 (2 / 3) (-1) ∧
    basePDigit 5 (2 / 3) (-2) ≠ basePDigit 5 (2 / 3) (-1) := by
  simp only [basePDigit_neg_eq_floor_emod]
  decide +kernel

example : (⌊(2 / 3 : ℚ) * 5 ^ (3 : ℤ)⌋ ≡ ⌊(2 / 3 : ℚ) * 5 ^ (1 : ℤ)⌋ [ZMOD 5]) ∧
    ¬ (⌊(2 / 3 : ℚ) * 5 ^ (2 : ℤ)⌋ ≡ ⌊(2 / 3 : ℚ) * 5 ^ (1 : ℤ)⌋ [ZMOD 5]) :=
  by decide +kernel

-- Scaling by 5^D(5^L-1) at D = 0 clears the denominator for L = 2, but not for L = 1.
example : ((2 / 3 : ℚ) * 5 ^ (0 : ℤ) * (5 ^ (2 : ℕ) - 1)).den = 1 ∧
    ((2 / 3 : ℚ) * 5 ^ (0 : ℤ) * (5 ^ (1 : ℕ) - 1)).den = 3 := by decide +kernel

example : ((4 : ℚ) * 2 ^ (-2 : ℤ) * (2 ^ (1 : ℕ) - 1)).den = 1 ∧
    ((4 : ℚ) * 2 ^ (-3 : ℤ) * (2 ^ (1 : ℕ) - 1)).den = 2 := by decide +kernel

private theorem binary_four_tail (k : ℤ) (hk : -1 ≤ k) :
    basePDigit 2 4 (-(k + 1)) = basePDigit 2 4 (-k) := by
  apply (basePDigit_neg_eq_iff 2 4 4 _ _).mpr
  have hf (j : ℤ) (hj : -1 ≤ j) : ⌊(4 : ℚ) * 2 ^ j⌋ % 2 = 0 := by
    have hrew : (4 : ℚ) * 2 ^ j = 2 ^ (j + 2) := by
      rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm]
      norm_num
    obtain ⟨n, hn⟩ : ∃ n : ℕ, j + 2 = (n : ℤ) + 1 := ⟨(j + 1).toNat, by omega⟩
    have hpow : ⌊(2 : ℚ) ^ (n + 1)⌋ = (2 : ℤ) ^ (n + 1) := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using
        (Int.floor_intCast (R := ℚ) ((2 : ℤ) ^ (n + 1)))
    rw [hrew, hn, ← Int.natCast_succ, zpow_natCast, hpow, pow_succ]
    simp
  change ⌊(4 : ℚ) * 2 ^ (k + 1)⌋ % 2 = ⌊(4 : ℚ) * 2 ^ k⌋ % 2
  rw [hf _ (by omega), hf _ hk]

-- Starting one step earlier includes the last nonzero digit of 4.
example : basePDigit 2 4 (-(-1 : ℤ)) = 0 ∧ basePDigit 2 4 (-(-2 : ℤ)) = 1 := by
  simp only [basePDigit_neg_eq_floor_emod]
  decide +kernel

-- A client converts the independently proved tail into a bound on the delay and period.
example : basePPeriod 2 4 ∣ 1 ∧ basePDelay 2 4 ≤ -2 :=
  (basePDigit_eventually_periodic_iff 2 (x := 4) (by decide) (-2) (L := 1) (by decide)).mp
    binary_four_tail


private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma two_thirds_base_five_period_delay :
    basePPeriod 5 (2 / 3) = 2 ∧ basePDelay 5 (2 / 3) = 0 := by
  let criterion := den_mul_zpow_mul_pow_sub_one_eq_one_iff 5 (x := 2 / 3) (by norm_num)
  have h : basePPeriod 5 (2 / 3) ∣ 2 ∧ basePDelay 5 (2 / 3) ≤ 0 :=
    (criterion 0 (L := 2) (by decide)).mp (by decide +kernel)
  have hperiod : basePPeriod 5 (2 / 3) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h.1 with h₁ | h₂
    · have hden := (criterion 0 (L := 1) (by decide)).mpr ⟨by simp [h₁], h.2⟩
      exact False.elim ((by decide +kernel : ¬ ((2 / 3 : ℚ) * 5 ^ (0 : ℤ) * (5 ^ (1 : ℕ) - 1)).den = 1) hden)
    · exact h₂
  refine ⟨hperiod, le_antisymm h.2 ?_⟩
  by_contra! hlt
  have hden := (criterion (-1) (L := 2) (by decide)).mpr ⟨h.1, by omega⟩
  exact (by decide +kernel : ¬ ((2 / 3 : ℚ) * 5 ^ (-1 : ℤ) * (5 ^ (2 : ℕ) - 1)).den = 1) hden

-- The first three fractional parts are 2/3, 1/3, and 2/3.
example : Int.fract ((2 / 3 : ℚ) * 5 ^ (0 : ℤ)) = 2 / 3 ∧
    Int.fract ((2 / 3 : ℚ) * 5 ^ (1 : ℤ)) = 1 / 3 ∧
    Int.fract ((2 / 3 : ℚ) * 5 ^ (2 : ℤ)) = 2 / 3 := by
  decide +kernel

-- The fractional-part average is (2/3 + 1/3)/2, independent of the digit average.
example :
    (∑ n ∈ Finset.Ico (basePDelay 5 (2 / 3)) (basePDelay 5 (2 / 3) + basePPeriod 5 (2 / 3)),
      Int.fract ((2 / 3 : ℚ) * 5 ^ n)) / basePPeriod 5 (2 / 3) = 1 / 2 := by
  rw [two_thirds_base_five_period_delay.1, two_thirds_base_five_period_delay.2]
  decide +kernel

-- The digit average is (3 + 1)/2, so dividing by 5 - 1 gives the same result.
example : basePDigitAverage 5 (2 / 3) / (5 - 1 : ℚ) = 1 / 2 := by
  rw [basePDigitAverage_eq_sum_Ico, two_thirds_base_five_period_delay.1,
    two_thirds_base_five_period_delay.2, show Finset.Ico (0 : ℤ) (0 + (↑(2 : ℕ) : ℤ)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  simp only [basePDigit_neg_eq_floor_emod]
  decide +kernel

example : Int.fract ((2 / 3 : ℚ) * 5 ^ (2 : ℤ)) = Int.fract (2 / 3 : ℚ) := by
  have h := (fract_mul_pow_periodic 5 (x := 2 / 3) (by norm_num)).1 0
    two_thirds_base_five_period_delay.2.le
  simpa only [two_thirds_base_five_period_delay.1, zero_add, zpow_zero, mul_one, Nat.cast_ofNat]
    using h

end MathlibExtTest.NumberTheory.HigherANumbersBasePDigitPeriod
