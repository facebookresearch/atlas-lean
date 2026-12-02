/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModFour

open MetaMathlibExt PowerSeries

namespace MetaMathlibExt

private theorem not_mem_range_pentagonal_of_three_le_of_lt_five {n : ℕ}
    (h₃ : 3 ≤ n) (h₅ : n < 5) : n ∉ Set.range pentagonal := by
  rintro ⟨k, hk⟩
  rcases le_or_gt 0 k with h | h
  · by_cases h₂ : 2 ≤ k
    · have hm := pentagonal_strictMonoOn.monotoneOn (show (2 : ℤ) ∈ Set.Ici 0 by decide)
        (show k ∈ Set.Ici 0 from h) h₂
      rw [hk] at hm
      norm_num [pentagonal_def] at hm
      omega
    · interval_cases k <;> norm_num [pentagonal_def] at hk <;> omega
  · by_cases h₂ : k ≤ -2
    · have hm := pentagonal_strictAntiOn.antitoneOn (show k ∈ Set.Iic 0 from h.le)
        (show (-2 : ℤ) ∈ Set.Iic 0 by decide) h₂
      rw [hk] at hm
      norm_num [pentagonal_def] at hm
      omega
    · have : k = -1 := by omega
      rw [this] at hk
      norm_num [pentagonal_def] at hk
      omega

private theorem coeff_pentagonal_lt_five {n : ℕ} (hn : n < 5) :
    coeff n (pentagonalSeries ℤ) = if n = 0 then 1 else if n = 1 ∨ n = 2 then -1 else 0 := by
  have hp₀ : coeff 0 (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (by decide)]
  have hp₁ : coeff 1 (pentagonalSeries ℤ) = -1 := by
    rw [show 1 = pentagonal 1 by norm_num [pentagonal_def], coeff_pentagonalSeries_pentagonal]
    simp
  have hp₂ : coeff 2 (pentagonalSeries ℤ) = -1 := by
    rw [show 2 = pentagonal (-1) by norm_num [pentagonal_def], coeff_pentagonalSeries_pentagonal]
    simp
  by_cases h₃ : 3 ≤ n
  · rw [coeff_pentagonalSeries_eq_zero ℤ (not_mem_range_pentagonal_of_three_le_of_lt_five h₃ hn)]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
  · interval_cases n <;> simp [hp₀, hp₁, hp₂]

-- Only the pentagonal exponents 0, 1 and 2 can occur before degree 5.
private theorem coeff_euler_lt_five {n k : ℕ} (hn : n < 5) (hk : 0 < k) :
    coeff n (qEulerProduct k) = if n = 0 then 1 else if n = k ∨ n = k * 2 then -1 else 0 := by
  rw [qEulerProduct_eq_expand k hk.ne', coeff_expand]
  by_cases hd : k ∣ n
  · rw [ite_eq_left hd]
    obtain ⟨j, rfl⟩ := hd
    have hj := lt_of_le_of_lt (Nat.le_mul_of_pos_left j hk) hn
    have h₁ : k * j = k ↔ j = 1 := by
      simpa only [Nat.mul_one] using (Nat.mul_right_inj hk.ne' : k * j = k * 1 ↔ j = 1)
    rw [Nat.mul_div_cancel_left _ hk, coeff_pentagonal_lt_five hj]
    simp [hk.ne', h₁, Nat.mul_right_inj hk.ne']
  · have h₀ : n ≠ 0 := by rintro rfl; exact hd (dvd_zero k)
    have h₁ : n ≠ k := by rintro rfl; exact hd (dvd_refl _)
    have h₂ : n ≠ k * 2 := by rintro rfl; exact hd (dvd_mul_right k 2)
    simp [hd, h₀, h₁, h₂]

private theorem anti₁ : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
private theorem anti₂ : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
private theorem anti₃ : Finset.antidiagonal (3 : ℕ) = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
private theorem anti₄ :
    Finset.antidiagonal (4 : ℕ) = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide

-- Solve the triangular coefficient equations from the original integral generating function.
private theorem small_counts :
    oddDesignatedSummandsCount 1 = 1 ∧ oddDesignatedSummandsCount 2 = 2 ∧
    oddDesignatedSummandsCount 3 = 4 ∧ oddDesignatedSummandsCount 4 = 5 := by
  have h₁ := congrArg (coeff 1) oddDesignatedSummandsCount_generatingFunction
  have h₂ := congrArg (coeff 2) oddDesignatedSummandsCount_generatingFunction
  have h₃ := congrArg (coeff 3) oddDesignatedSummandsCount_generatingFunction
  have h₄ := congrArg (coeff 4) oddDesignatedSummandsCount_generatingFunction
  simp (disch := decide) [pow_two, coeff_mul, anti₁, anti₂, anti₃, anti₄,
    coeff_euler_lt_five, oddDesignatedSummandsCount_zero] at h₁ h₂ h₃ h₄
  exact ⟨by omega, by omega, by omega, by omega⟩

-- These two distinct counts are congruent without using the new theorem.
example : oddDesignatedSummandsCount 4 ≡ oddDesignatedSummandsCount 1 [ZMOD 4] := by
  rw [small_counts.2.2.2, small_counts.1]
  decide

local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 4))
local notation "𝔉" k:arg => red (qEulerProduct k)
local notation "G" => red (PowerSeries.mk oddDesignatedSummandsCount)

-- Check the first odd and first positive even coefficients of the cleared reduced generating
-- function directly from the integral counts and Euler products, not from the new identity.
example :
    coeff 1 (𝔉 6 ^ 2 * G) = coeff 1 (𝔉 2 ^ 6 + X * 𝔉 6 ^ 2 * 𝔉 12 ^ 2) ∧
    coeff 2 (𝔉 6 ^ 2 * G) = coeff 2 (𝔉 2 ^ 6 + X * 𝔉 6 ^ 2 * 𝔉 12 ^ 2) := by
  simp (disch := decide) [pow_succ, coeff_mul, coeff_X, coeff_map, anti₁, anti₂,
    coeff_euler_lt_five, oddDesignatedSummandsCount_zero, small_counts.1, small_counts.2.1];
    decide

example : (4 : ℤ) ∣ oddDesignatedSummandsCount 4 - oddDesignatedSummandsCount 1 :=
  Int.modEq_iff_dvd.mp (oddDesignatedSummandsCount_four_mul_mod_four 1).symm

end MetaMathlibExt
