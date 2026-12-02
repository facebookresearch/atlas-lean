/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Expand
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands

open MetaMathlibExt PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt.oddDesignatedSummandsCount_odd_args_mod_four

local notation "𝔣" => qEulerProduct

private lemma coeff_euler_eq_zero_of_pos_of_lt {n k : ℕ} (hn : 0 < n) (h : n < k) :
    coeff n (𝔣 k) = 0 := by
  rw [qEulerProduct_eq_expand k (by omega),
    coeff_expand_of_not_dvd _ _ _ (fun hd => (not_le_of_gt h) (Nat.le_of_dvd hn hd))]

private lemma coeff_euler_one : coeff 1 (𝔣 1) = -1 := by
  rw [qEulerProduct_one, show 1 = pentagonal 1 by norm_num [pentagonal_def],
    coeff_pentagonalSeries_pentagonal]
  simp

private lemma count_one : oddDesignatedSummandsCount 1 = 1 := by
  have h := congrArg (coeff 1) oddDesignatedSummandsCount_generatingFunction
  simp (disch := decide) [coeff_one_mul, coeff_one_pow, constantCoeff_qEulerProduct,
    coeff_euler_eq_zero_of_pos_of_lt, coeff_euler_one, constantCoeff_mk,
    oddDesignatedSummandsCount_zero] at h
  omega

-- The initial counts are one, including the first odd index outside the progressions.
example : oddDesignatedSummandsCount 0 = 1 ∧ oddDesignatedSummandsCount 1 = 1 :=
  ⟨oddDesignatedSummandsCount_zero, count_one⟩

private lemma count_two_and_three :
    oddDesignatedSummandsCount 2 = 2 ∧ oddDesignatedSummandsCount 3 = 4 := by
  have hf₂ : coeff 2 (𝔣 1) = -1 := by
    rw [qEulerProduct_one, show 2 = pentagonal (-1) by norm_num [pentagonal_def],
      coeff_pentagonalSeries_pentagonal]
    simp
  have hf₃ : coeff 3 (𝔣 1) = 0 := by
    rw [qEulerProduct_one]
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨k, hk⟩
    rcases le_or_gt 0 k with hk₀ | hk₀
    · by_cases h : 2 ≤ k
      · have hm := pentagonal_strictMonoOn.monotoneOn (show (2 : ℤ) ∈ Set.Ici 0 by decide)
          (show k ∈ Set.Ici 0 from hk₀) h
        rw [hk] at hm
        norm_num [pentagonal_def] at hm
      · interval_cases k <;> norm_num [pentagonal_def] at hk
    · by_cases h : k ≤ -2
      · have hm := pentagonal_strictAntiOn.antitoneOn (show k ∈ Set.Iic 0 from hk₀.le)
          (show (-2 : ℤ) ∈ Set.Iic 0 by decide) h
        rw [hk] at hm
        norm_num [pentagonal_def] at hm
      · have : k = -1 := by omega
        norm_num [this, pentagonal_def] at hk
  have hf₃' : coeff 3 (𝔣 3) = -1 := by
    rw [qEulerProduct_eq_expand 3 (by decide), ← qEulerProduct_one]
    exact (coeff_expand_mul 3 (by decide) (𝔣 1) 1).trans coeff_euler_one
  have a₁ : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have a₂ : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  have a₃ : Finset.antidiagonal (3 : ℕ) = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  have h₂ := congrArg (coeff 2) oddDesignatedSummandsCount_generatingFunction
  have h₃ := congrArg (coeff 3) oddDesignatedSummandsCount_generatingFunction
  have hpow : 𝔣 6 ^ 2 = 𝔣 6 * 𝔣 6 := pow_two _
  simp (disch := decide) [hpow, coeff_mul, a₁, a₂, a₃, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct, coeff_euler_eq_zero_of_pos_of_lt, coeff_euler_one, hf₂, hf₃,
    hf₃', oddDesignatedSummandsCount_zero, count_one] at h₂ h₃
  constructor <;> omega

-- Independently check the first nonconstant coefficient in both cleared identities.
example :
    coeff 1 (𝔣 1 ^ 2 * 𝔣 3 ^ 2 * 𝔣 12 ^ 2 *
        PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n))) =
      coeff 1 (𝔣 4 ^ 2 * 𝔣 6 ^ 4) ∧
    coeff 1 (𝔣 1 ^ 4 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 *
        PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n + 1))) =
      coeff 1 (𝔣 2 ^ 6 * 𝔣 12 ^ 2) := by
  simp (disch := decide) [coeff_one_mul, coeff_one_pow, constantCoeff_qEulerProduct,
    coeff_euler_eq_zero_of_pos_of_lt, coeff_euler_one, constantCoeff_mk,
    oddDesignatedSummandsCount_zero, count_one, count_two_and_three.1, count_two_and_three.2]

-- A client can read off the constant term of the cleared odd series.
example :
    coeff 0 (𝔣 1 ^ 4 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 *
      PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n + 1))) = 1 := by
  have h := congrArg (coeff 0) oddDesignatedSummandsCount_two_dissection.2
  rw [h]
  simp (disch := decide) [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct]

-- Each of these three indices lies on just one of the progressions.
example : (4 : ℤ) ∣ oddDesignatedSummandsCount 7 ∧ (4 : ℤ) ∣ oddDesignatedSummandsCount 9 ∧
    (4 : ℤ) ∣ oddDesignatedSummandsCount 5 :=
  ⟨Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_odd_args_mod_four 1).1,
    Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_odd_args_mod_four 1).2.1,
    Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_odd_args_mod_four 0).2.2⟩

end MetaMathlibExt.oddDesignatedSummandsCount_odd_args_mod_four
