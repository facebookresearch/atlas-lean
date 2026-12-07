/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaEq
import MathlibExt.NumberTheory.HigherANumbersDeltaDigitCriterion
import Mathlib.Tactic.NormNum

/-!
# Tests for the sum of `δ` up to `⌊p^n/x⌋`

Evaluate both sides of `MetaMathlibExt.sum_higherANumberDelta_eq` at `p = 5`, `d = 4`
(where `τ = 3/2` and `τ_D = 2`): once with `x = 2`, `n = 1`, where the main term, the
fractional-part sum and the correction sum at `e = 1` are nonzero (the one at `e = 0`
vanishes), and once with `x = 1`, `n = 0`.
-/

namespace MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaEq

open Finset MetaMathlibExt

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma tauDen_five_four : tauDen 5 4 = 2 := by
  have h₂ : tauDen 5 4 ∣ 2 := (towerTau_mul_integral_iff 5 4 2).mp
    ⟨3, by rw [towerTau_mul_natCast]; norm_num⟩
  have h₁ : tauDen 5 4 ≠ 1 := by
    intro h
    have hdiv : tauDen 5 4 ∣ 1 := by rw [h]
    obtain ⟨z, hz⟩ := (towerTau_mul_integral_iff 5 4 1).mpr hdiv
    rw [towerTau_mul_natCast] at hz
    have hf := congrArg (fun t : ℚ => ⌊t⌋) hz
    norm_num at hf
    norm_num [hf] at hz
  exact ((Nat.dvd_prime Nat.prime_two).mp h₂).resolve_left h₁

private lemma deltaZero_five_four_one : higherANumberDeltaZero 5 4 1 = 1 := by
  rw [higherANumberDeltaZero_eq_of_not_dvd (by decide : ¬ 5 ∣ 1)]
  exact higherANumberDelta_five_four.1

private lemma deltaZero_five_four_two : higherANumberDeltaZero 5 4 2 = 0 := by
  rw [higherANumberDeltaZero_eq_of_not_dvd (by decide : ¬ 5 ∣ 2)]
  exact higherANumberDelta_five_four.2

-- With `x = 2` and `n = 1` the cutoff is `2` and both sides equal `1`.
example : ∑ i ∈ Icc 1 2, (higherANumberDelta 5 4 i : ℚ) = 1 := by
  have hmain := sum_higherANumberDelta_eq (p := 5) (d := 4) (by decide)
    (x := (2 : ℚ)) (by norm_num) 1
  have hfloor : ⌊((5 : ℕ) : ℚ) ^ 1 / (2 : ℚ)⌋₊ = 2 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hrange : range (1 + 1) = ({0, 1} : Finset ℕ) := by decide
  have hf0 : Int.fract ((2 : ℚ)⁻¹ * 1) = 1 / 2 := by
    have he : ((2 : ℚ)⁻¹ * 1) = 1 / 2 := by norm_num
    rw [he]
    exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hf1 : Int.fract ((2 : ℚ)⁻¹ * ((5 : ℕ) : ℚ)) = 1 / 2 := by
    have he : ((2 : ℚ)⁻¹ * ((5 : ℕ) : ℚ)) = 1 / 2 + ((2 : ℕ) : ℚ) := by norm_num
    rw [he, Int.fract_add_natCast]
    exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have hF0 : deltaZeroSumCorrection 5 4 (2 : ℚ)⁻¹ 0 = 0 := by
    have hfl : ⌊(2 : ℚ)⁻¹ * ((5 : ℕ) : ℚ) ^ (0 : ℕ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by norm_num)
    simp only [deltaZeroSumCorrection, hfl, tauDen_five_four]
    have hempty : Icc 1 (0 % (2 * 5)) = (∅ : Finset ℕ) := by decide
    rw [hempty, Finset.sum_empty]
  have hF1 : deltaZeroSumCorrection 5 4 (2 : ℚ)⁻¹ 1 = 3 / 5 := by
    have hfl : ⌊(2 : ℚ)⁻¹ * ((5 : ℕ) : ℚ) ^ (1 : ℕ)⌋₊ = 2 :=
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    simp only [deltaZeroSumCorrection, hfl, tauDen_five_four]
    have hmod : (2 : ℕ) % (2 * 5) = 2 := by decide
    have hIcc : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hmod, hIcc,
      Finset.sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) from by decide),
      Finset.sum_singleton, deltaZero_five_four_one, deltaZero_five_four_two]
    norm_num
  rw [hfloor, tauDen_five_four, hrange] at hmain
  simp only [Finset.sum_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) from by decide),
    Finset.sum_singleton, pow_zero, pow_one] at hmain
  rw [hf0, hf1, hF0, hF1] at hmain
  norm_num at hmain
  exact hmain

-- With `x = 1` and `n = 0` the cutoff is `1` and both sides equal `1`.
example : ∑ i ∈ Icc 1 1, (higherANumberDelta 5 4 i : ℚ) = 1 := by
  have hmain := sum_higherANumberDelta_eq (p := 5) (d := 4) (by decide)
    (x := (1 : ℚ)) (by norm_num) 0
  have hfloor : ⌊((5 : ℕ) : ℚ) ^ 0 / (1 : ℚ)⌋₊ = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hrange : range (0 + 1) = ({0} : Finset ℕ) := by decide
  have hf0 : Int.fract ((1 : ℚ)⁻¹ * 1) = 0 := by
    have he : ((1 : ℚ)⁻¹ * 1) = 1 := by norm_num
    rw [he, Int.fract_one]
  have hF0 : deltaZeroSumCorrection 5 4 (1 : ℚ)⁻¹ 0 = 4 / 5 := by
    have hfl : ⌊(1 : ℚ)⁻¹ * ((5 : ℕ) : ℚ) ^ (0 : ℕ)⌋₊ = 1 :=
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    simp only [deltaZeroSumCorrection, hfl, tauDen_five_four]
    have hmod : (1 : ℕ) % (2 * 5) = 1 := by decide
    have hIcc : Icc 1 1 = ({1} : Finset ℕ) := by decide
    rw [hmod, hIcc, Finset.sum_singleton, deltaZero_five_four_one]
    norm_num
  rw [hfloor, tauDen_five_four, hrange] at hmain
  simp only [Finset.sum_singleton, pow_zero] at hmain
  rw [hf0, hF0] at hmain
  norm_num at hmain ⊢
  exact hmain

end MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaEq
