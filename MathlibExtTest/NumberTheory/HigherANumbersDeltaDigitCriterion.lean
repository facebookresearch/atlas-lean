/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersDeltaDigitCriterion
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the higher `a`-number rounding indicator

Compute digits from floor residues and test the digit criterion, reflection, and periodicity.
-/

namespace MathlibExtTest.NumberTheory.HigherANumbersDeltaDigitCriterion

open MetaMathlibExt

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private lemma tauDen_five_four : tauDen 5 4 = 2 := by
  have h₂ : tauDen 5 4 ∣ 2 := (towerTau_mul_integral_iff 5 4 2).mp
    ⟨3, by rw [towerTau_mul_natCast]; norm_num⟩
  have h₁ : ¬ tauDen 5 4 ∣ 1 := by
    intro h
    obtain ⟨z, hz⟩ := (towerTau_mul_integral_iff 5 4 1).mpr h
    rw [towerTau_mul_natCast] at hz
    have hf := congrArg (fun t : ℚ => ⌊t⌋) hz
    norm_num at hf
    norm_num [hf] at hz
  exact ((Nat.dvd_prime Nat.prime_two).mp h₂).resolve_left fun h => h₁ (by rw [h])

-- In base 5, τ = 3/2 has units digit 1 and first fractional digit 2.
example : basePDigit 5 (towerTau 5 4 * 1) 0 = 1 ∧
    basePDigit 5 (towerTau 5 4 * 1) (-1) = 2 ∧ higherANumberDelta 5 4 1 = 1 :=
  ⟨by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq],
    by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq],
    higherANumberDelta_five_four.1⟩

-- For 2τ = 3 the order is reversed: the units digit is 3 and the fractional digit is 0.
example : basePDigit 5 (towerTau 5 4 * 2) 0 = 3 ∧
    basePDigit 5 (towerTau 5 4 * 2) (-1) = 0 ∧ higherANumberDelta 5 4 2 = 0 :=
  ⟨by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq],
    by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq],
    higherANumberDelta_five_four.2⟩

example : higherANumberDelta 5 4 1 = 1 :=
  (higherANumberDelta_eq_one_iff 5 4 (by decide) (i := 1) (by decide)).mp
    (by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq])

-- The binary case τ = 3 also has a larger units digit than fractional digit.
example : ¬ basePDigit 2 (towerTau 2 1 * 1) 0 < basePDigit 2 (towerTau 2 1 * 1) (-1) := by
  norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq]

example : higherANumberDelta 2 1 1 ≠ 1 :=
  mt (higherANumberDelta_eq_one_iff 2 1 (by decide) (i := 1) (by decide)).mpr
    (by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq])

-- For τ = 3/2, the nonintegral long reflection sends 1 to 9 and reverses the digit order.
example : higherANumberDelta 5 4 9 = 0 := by
  have h := (higherANumberDelta_reflection 5 4 (by decide)).1 1
    (by rw [tauDen_five_four]; decide) (by decide) (by rw [tauDen_five_four]; decide)
  rw [tauDen_five_four, higherANumberDelta_five_four.1] at h
  change 1 + higherANumberDelta 5 4 9 = 1 at h
  omega

-- The long reflection of 2 is 8. Both scaled values are integral.
example : higherANumberDelta 5 4 2 = 0 ∧ higherANumberDelta 5 4 8 = 0 := by
  have h := (higherANumberDelta_reflection 5 4 (by decide)).2.1 2
    (by rw [tauDen_five_four]; decide) (by decide) (by rw [tauDen_five_four])
  simpa only [tauDen_five_four] using h

-- The short reflection instead sends 1 to 3, with units digits 1 and 4.
example : higherANumberDelta 5 4 3 = 0 := by
  have h := (higherANumberDelta_reflection 5 4 (by decide)).2.2.1 1 (by decide)
    (by decide) (by rw [tauDen_five_four]; decide)
  change higherANumberDelta 5 4 1 + higherANumberDelta 5 4 3 = 1 at h
  rw [higherANumberDelta_five_four.1] at h
  omega

example : higherANumberDelta 5 4 2 = 0 :=
  (higherANumberDelta_reflection 5 4 (by decide)).2.2.2 2 (by decide) (by decide)
    (by rw [tauDen_five_four])

-- At p = 2 and d = 1 there are no nonintegral indices; the long reflection fixes 1.
example : higherANumberDelta 2 1 1 = 0 :=
  ((higherANumberDelta_reflection 2 1 (by decide)).2.1 1 (by rw [tauDen_one]; decide)
    (by decide) (by rw [tauDen_one])).1

-- Scaling: 2τ = 3 and 10τ = 15 = (30)₅. The comparison at 10 decides at digit 1.
example : higherANumberDelta 5 4 (5 * 2) = higherANumberDelta 5 4 2 := by
  rw [higherANumberDelta_five_four.2, higherANumberDelta_eq_zero_iff]
  refine ⟨1, ?_, by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq]⟩
  intro j hj
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq]

-- Translation: at 1 and 11, the units digit is 1 and the first fractional digit is 2.
example : higherANumberDeltaZero 5 4 1 = 1 ∧ higherANumberDeltaZero 5 4 (1 + 2 * 5) = 1 := by
  constructor
  · rw [higherANumberDeltaZero_eq_of_not_dvd (show ¬ 5 ∣ 1 by decide)]
    exact higherANumberDelta_five_four.1
  · rw [higherANumberDeltaZero_eq_of_not_dvd (show ¬ 5 ∣ 1 + 2 * 5 by decide)]
    exact (higherANumberDelta_eq_one_iff 5 4 (by decide) (by decide)).mp
      (by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq])

-- The nondivisible reflection pair at 1 and 9 has values 1 and 0.
example : higherANumberDeltaZero 5 4 1 + higherANumberDeltaZero 5 4 (2 * 5 - 1) = 1 := by
  rw [higherANumberDeltaZero_eq_of_not_dvd (show ¬ 5 ∣ 1 by decide),
    higherANumberDeltaZero_eq_of_not_dvd (show ¬ 5 ∣ 2 * 5 - 1 by decide),
    higherANumberDelta_five_four.1]
  have h : higherANumberDelta 5 4 (2 * 5 - 1) = 0 := by
    rw [higherANumberDelta_eq_zero_iff]
    exact ⟨0, by simp, by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq]⟩
  rw [h]

-- When the denominator divides an index, such as 2 or 8, both fractional digits are zero.
example : higherANumberDeltaZero 5 4 2 = 0 ∧ higherANumberDeltaZero 5 4 (2 * 5 - 2) = 0 := by
  rw [higherANumberDeltaZero_eq_of_not_dvd (show ¬ 5 ∣ 2 by decide),
    higherANumberDeltaZero_eq_of_not_dvd (show ¬ 5 ∣ 2 * 5 - 2 by decide),
    higherANumberDelta_five_four.2, higherANumberDelta_eq_zero_iff 5 4 (2 * 5 - 2)]
  exact ⟨rfl, ⟨0, by simp, by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq]⟩⟩

-- When p divides an index, the modified indicator vanishes, including at both endpoints.
example : higherANumberDeltaZero 5 4 0 = 0 ∧ higherANumberDeltaZero 5 4 (2 * 5) = 0 :=
  ⟨higherANumberDeltaZero_zero 5 4, higherANumberDeltaZero_eq_zero_of_dvd (by decide)⟩

-- A client at p = 5 uses the period of the modified indicator.
example : higherANumberDeltaZero 5 4 1 = higherANumberDeltaZero 5 4 11 := by
  simpa only [tauDen_five_four] using (higherANumberDelta_periodicity 5 4 (by decide)).2.1 1

open Finset in
-- At p = 2 and d = 1, the two terms are zero: 3 has no fractional digit and 2 is a multiple of p.
example : (∑ i ∈ Icc 1 (tauDen 2 1 * 2), (higherANumberDeltaZero 2 1 i : ℚ)) /
    (tauDen 2 1 * 2) = 0 := by
  have h₁ : higherANumberDeltaZero 2 1 1 = 0 := by
    rw [higherANumberDeltaZero_eq_of_not_dvd (by decide), higherANumberDelta_eq_zero_iff]
    exact ⟨0, by simp, by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq]⟩
  have h₂ : higherANumberDeltaZero 2 1 2 = 0 := higherANumberDeltaZero_eq_zero_of_dvd (by decide)
  norm_num [tauDen_one, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, h₁, h₂]

open Finset in
-- For τ = 3/2 the digit comparisons give ones exactly at 1 and 7 in the first ten terms.
example : (∑ i ∈ Icc 1 (tauDen 5 4 * 5), (higherANumberDeltaZero 5 4 i : ℚ)) /
    (tauDen 5 4 * 5) = 1 / 5 := by
  have hterm (i : ℕ) (hi : i ∈ Icc 1 10) :
      higherANumberDeltaZero 5 4 i = if i = 1 ∨ i = 7 then 1 else 0 := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    interval_cases i <;>
      first
      | exact higherANumberDeltaZero_eq_zero_of_dvd (by decide)
      | rw [higherANumberDeltaZero_eq_of_not_dvd (by decide)]
        first
        | exact (higherANumberDelta_eq_one_iff 5 4 (by decide) (by decide)).mp
            (by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq])
        | exact (higherANumberDelta_eq_zero_iff 5 4 _).mpr
            ⟨0, by simp, by norm_num [basePDigit_eq_floor_mul_zpow, towerTau_eq]⟩
  have hc : ((Icc 1 10).filter (fun i => i = 1 ∨ i = 7)).card = 2 := by decide
  have hsum : (∑ i ∈ Icc 1 10, (higherANumberDeltaZero 5 4 i : ℚ)) = 2 := by
    calc
      _ = ∑ i ∈ Icc 1 10, (if i = 1 ∨ i = 7 then (1 : ℚ) else 0) := by
        refine sum_congr rfl fun i hi => ?_
        rw [hterm i hi, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      _ = _ := by rw [← sum_filter]; simp [hc]
  rw [tauDen_five_four]
  norm_num [hsum]

open Finset in
example : (∑ i ∈ Icc 1 10, (higherANumberDeltaZero 5 4 i : ℚ)) / 10 = 1 / 5 := by
  have h := higherANumberDeltaZero_average 5 4 (by decide)
  norm_num [tauDen_five_four] at h ⊢
  exact h

end MathlibExtTest.NumberTheory.HigherANumbersDeltaDigitCriterion
