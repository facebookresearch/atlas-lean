/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaPeriodic
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.HigherANumbersDeltaDigitCriterion

/-!
# Tests for eventual periodicity of the rounding-indicator sums

The examples exercise correction periodicity and sums over a period for zero, positive,
and negative delays, with `p = 5`, `d = 4`, and period `2`.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Proposition 5.
-/

namespace MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaPeriodic

open MetaMathlibExt Finset

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma rational_parts (a b : ℕ) (hb : 0 < b) (hab : a.Coprime b) :
    ((a : ℚ) / b).num = (a : ℤ) ∧ ((a : ℚ) / b).den = b := by
  have hn : ((a : ℚ) / b).num = (a : ℤ) :=
    Rat.num_div_eq_of_coprime (by exact_mod_cast hb) (by simpa using hab)
  have hd : (((a : ℚ) / b).den : ℤ) = b :=
    Rat.den_div_eq_of_coprime (by exact_mod_cast hb) (by simpa using hab)
  exact ⟨hn, by exact_mod_cast hd⟩

private lemma tau_den_two : tauDen 5 4 = 2 := by
  unfold tauDen
  have ht : towerTau 5 4 = (3 / 2 : ℚ) := by norm_num [towerTau]
  rw [ht]
  simpa only [Nat.cast_ofNat] using (rational_parts 3 2 (by decide) (by decide)).2

private lemma parameters (x : ℚ) (a b va vb : ℕ)
    (hx : 0 < x) (hn : x.num = a) (hb : x.den = b)
    (ha : multiplicity 5 a = va) (hd : multiplicity 5 b = vb)
    (hden : b / 5 ^ vb = 2) (hnum : a / 5 ^ va = 3) :
    primeToPDen 5 x = tauDen 5 4 ∧ basePDelay 5 x⁻¹ = (va : ℤ) - vb ∧
      basePPeriod 5 x⁻¹ = 2 := by
  have hna : x.num.natAbs = a := by rw [hn, Int.natAbs_natCast]
  have hdeninv : primeToPDen 5 x⁻¹ = 3 := by
    rw [primeToPDen, Rat.den_inv_of_ne_zero hx.ne', hna, Nat.padicValNat_def, ha]
    exact hnum
  refine ⟨?_, ?_, ?_⟩
  · rw [primeToPDen, hb, Nat.padicValNat_def, hd, hden, tau_den_two]
  · rw [basePDelay, padicValRat.inv, neg_neg, padicValRat_def, padicValInt, hna, hb, ha, hd]
  · rw [basePPeriod, hdeninv]
    exact orderOf_eq_prime (by decide) (by decide)

private lemma zero_delay : primeToPDen 5 (3 / 2) = tauDen 5 4 ∧
    basePDelay 5 (3 / 2 : ℚ)⁻¹ = 0 ∧ basePPeriod 5 (3 / 2 : ℚ)⁻¹ = 2 := by
  have h := rational_parts 3 2 (by decide) (by decide)
  have h3 : multiplicity 5 3 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
  have h2 : multiplicity 5 2 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
  simpa using parameters (3 / 2) 3 2 0 0 (by norm_num) h.1 h.2 h3 h2 (by decide) (by decide)

private lemma positive_delay : primeToPDen 5 (15 / 2) = tauDen 5 4 ∧
    basePDelay 5 (15 / 2 : ℚ)⁻¹ = 1 ∧ basePPeriod 5 (15 / 2 : ℚ)⁻¹ = 2 := by
  have h := rational_parts 15 2 (by decide) (by decide)
  have h15 : multiplicity 5 15 = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  have h2 : multiplicity 5 2 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
  simpa using parameters (15 / 2) 15 2 1 0 (by norm_num) h.1 h.2 h15 h2 (by decide) (by decide)

private lemma negative_delay : primeToPDen 5 (3 / 10) = tauDen 5 4 ∧
    basePDelay 5 (3 / 10 : ℚ)⁻¹ = -1 ∧ basePPeriod 5 (3 / 10 : ℚ)⁻¹ = 2 := by
  have h := rational_parts 3 10 (by decide) (by decide)
  have h3 : multiplicity 5 3 = 0 := multiplicity_eq_zero_of_not_dvd (by norm_num)
  have h10 : multiplicity 5 10 = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  simpa using parameters (3 / 10) 3 10 0 1 (by norm_num) h.1 h.2 h3 h10 (by decide) (by decide)

example : deltaZeroSumCorrection 5 4 (3 / 2 : ℚ)⁻¹ 4 =
    deltaZeroSumCorrection 5 4 (3 / 2 : ℚ)⁻¹ 2 := by
  have h := (sum_higherANumberDelta_periodic 5 4 (by decide) (by norm_num) zero_delay.1).1 2
  simpa only [zero_delay.2.2] using h (by rw [zero_delay.2.1]; norm_num)

example : deltaZeroSumCorrection 5 4 (15 / 2 : ℚ)⁻¹ 5 =
    deltaZeroSumCorrection 5 4 (15 / 2 : ℚ)⁻¹ 3 := by
  have h := (sum_higherANumberDelta_periodic 5 4 (by decide) (by norm_num) positive_delay.1).1 3
  simpa only [positive_delay.2.2] using h (by rw [positive_delay.2.1]; norm_num)

example : deltaZeroSumCorrection 5 4 (3 / 10 : ℚ)⁻¹ 3 =
    deltaZeroSumCorrection 5 4 (3 / 10 : ℚ)⁻¹ 1 := by
  have h := (sum_higherANumberDelta_periodic 5 4 (by decide) (by norm_num) negative_delay.1).1 1
  simpa only [negative_delay.2.2] using h (by rw [negative_delay.2.1]; norm_num)

private lemma sum_over_period (x : ℚ) (s n : ℕ) (hx : 0 < x)
    (hxD : primeToPDen 5 x = tauDen 5 4) (hperiod : basePPeriod 5 x⁻¹ = 2)
    (hs : (basePDelay 5 x⁻¹ + 1).toNat = s) (hn : basePDelay 5 x⁻¹ ≤ n) :
    (∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ (n + 2) / x⌋₊, (higherANumberDelta 5 4 i : ℚ)) -
        (∑ i ∈ Icc 1 ⌊(5 : ℚ) ^ n / x⌋₊, (higherANumberDelta 5 4 i : ℚ)) =
      1 / 2 * x⁻¹ * (1 - 1 / (tauDen 5 4 : ℚ)) * ((5 : ℚ) ^ (n + 2) - 5 ^ n) +
        (∑ e ∈ Ico s (s + 2), deltaZeroSumCorrection 5 4 x⁻¹ e) -
        basePDigitAverage 5 x⁻¹ / 5 * (1 - 1 / (tauDen 5 4 : ℚ)) := by
  obtain ⟨B, hB, hsum⟩ := (sum_higherANumberDelta_periodic 5 4 (by decide) hx hxD).2
  simp only [Nat.cast_ofNat] at hsum
  have hp := hB n hn
  rw [hperiod] at hp
  rw [hsum n hn, hsum (n + 2) (by omega), hp, hperiod, hs]
  push_cast
  ring

private lemma floor_bounds : ⌊(1250 / 3 : ℚ)⌋₊ = 416 ∧ ⌊(50 / 3 : ℚ)⌋₊ = 16 := by
  constructor
  · exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩

example : (∑ i ∈ Icc 1 416, (higherANumberDelta 5 4 i : ℚ)) -
    (∑ i ∈ Icc 1 16, (higherANumberDelta 5 4 i : ℚ)) =
      100 + (∑ e ∈ Ico 1 3, deltaZeroSumCorrection 5 4 (3 / 2 : ℚ)⁻¹ e) -
        basePDigitAverage 5 (3 / 2 : ℚ)⁻¹ / 5 * (1 - 1 / (tauDen 5 4 : ℚ)) := by
  have h := sum_over_period (3 / 2) 1 2 (by norm_num) zero_delay.1 zero_delay.2.2
    (by rw [zero_delay.2.1]; decide) (by rw [zero_delay.2.1]; norm_num)
  norm_num [tau_den_two] at h
  rw [floor_bounds.1, floor_bounds.2] at h
  convert h using 1
  norm_num [tau_den_two]

example : (∑ i ∈ Icc 1 416, (higherANumberDelta 5 4 i : ℚ)) -
    (∑ i ∈ Icc 1 16, (higherANumberDelta 5 4 i : ℚ)) =
      100 + (∑ e ∈ Ico 2 4, deltaZeroSumCorrection 5 4 (15 / 2 : ℚ)⁻¹ e) -
        basePDigitAverage 5 (15 / 2 : ℚ)⁻¹ / 5 * (1 - 1 / (tauDen 5 4 : ℚ)) := by
  have h := sum_over_period (15 / 2) 2 3 (by norm_num) positive_delay.1 positive_delay.2.2
    (by rw [positive_delay.2.1]; decide) (by rw [positive_delay.2.1]; norm_num)
  norm_num [tau_den_two] at h
  rw [floor_bounds.1, floor_bounds.2] at h
  convert h using 1
  norm_num [tau_den_two]

example : (∑ i ∈ Icc 1 416, (higherANumberDelta 5 4 i : ℚ)) -
    (∑ i ∈ Icc 1 16, (higherANumberDelta 5 4 i : ℚ)) =
      100 + (∑ e ∈ Ico 0 2, deltaZeroSumCorrection 5 4 (3 / 10 : ℚ)⁻¹ e) -
        basePDigitAverage 5 (3 / 10 : ℚ)⁻¹ / 5 * (1 - 1 / (tauDen 5 4 : ℚ)) := by
  have h := sum_over_period (3 / 10) 0 1 (by norm_num) negative_delay.1 negative_delay.2.2
    (by rw [negative_delay.2.1]; decide) (by rw [negative_delay.2.1]; norm_num)
  norm_num [tau_den_two] at h
  rw [floor_bounds.1, floor_bounds.2] at h
  convert h using 1
  norm_num [tau_den_two]

end MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaPeriodic
