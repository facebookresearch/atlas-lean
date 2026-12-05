/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodQuotientDvdAndSeedMemLucasPeriodSet
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for period quotients and seeds of `S(U)`

This module tests `lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet` on concrete
nondegenerate instances: the quotient bounds on the Fibonacci parameters `(1, -1)` at `5`
(quotient `4`), on `(5, 1)` at `5` and on `(-4, 3)` at `11` (quotient `2`), and every seed
case (`1`, `6`, `24`, `12`, `2`) on `(1, -1)`, `(3, -1)`, `(5, 1)`, `(3, 1)` and `(-4, 3)`.
Nondegeneracy of each instance follows from its positive discriminant.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 4.3.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodQuotientDvdAndSeedMemLucasPeriodSet

open MetaMathlibExt

private theorem Complex_div_four_re (D : ℤ) : (((D : ℂ) / 4).re) = ((D : ℝ)) / 4 := by simp

private theorem Complex_div_four_im (D : ℤ) : (((D : ℂ) / 4).im) = 0 := by simp

/-- Nondegeneracy from a positive discriminant and nonzero `P`: the two roots are real and
distinct in absolute value, so their quotient is `±1` only in the excluded cases. -/
private theorem isNondegenerate_of_pos_disc (P Q : ℤ) (hQ : Q ≠ 0)
    (hD : 0 < P ^ 2 - 4 * Q) (hP : P ≠ 0) : IsNondegenerateLucasPair P Q := by
  refine ⟨hQ, ?_⟩
  intro α β hadd hmul hfin
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hmul
    have hQ0 : Q = 0 := by exact_mod_cast hmul.symm
    exact hQ hQ0
  have hαroot : α ^ 2 - (P : ℂ) * α + (Q : ℂ) = 0 := by
    have h1 : (α + β) * α - α * β = α ^ 2 := by ring
    rw [hadd, hmul] at h1
    linear_combination -h1
  have hsq : (α - (P : ℂ) / 2) ^ 2 = ((P ^ 2 - 4 * Q : ℤ) : ℂ) / 4 := by
    have hcast : ((P ^ 2 - 4 * Q : ℤ) : ℂ) = (P : ℂ) ^ 2 - 4 * (Q : ℂ) := by simp
    rw [hcast]
    linear_combination hαroot
  have hDre : (0 : ℝ) < ((((P ^ 2 - 4 * Q : ℤ) : ℂ) / 4).re) := by
    rw [Complex_div_four_re]
    have h2 : (0 : ℝ) < (((P ^ 2 - 4 * Q : ℤ) : ℝ)) := by exact_mod_cast hD
    exact div_pos h2 (by norm_num)
  have hDim : ((((P ^ 2 - 4 * Q : ℤ) : ℂ) / 4).im) = 0 := Complex_div_four_im _
  have hzim : (α - (P : ℂ) / 2).im = 0 := by
    have him := congrArg Complex.im hsq
    rw [hDim] at him
    have hexpand : ((α - (P : ℂ) / 2) ^ 2).im =
        2 * (α - (P : ℂ) / 2).re * (α - (P : ℂ) / 2).im := by
      rw [pow_two, Complex.mul_im]
      ring
    rw [hexpand] at him
    rcases mul_eq_zero.mp him with h | h
    · rcases mul_eq_zero.mp h with h2 | hr
      · norm_num at h2
      · have hre := congrArg Complex.re hsq
        have hexpandre : ((α - (P : ℂ) / 2) ^ 2).re =
            (α - (P : ℂ) / 2).re ^ 2 - (α - (P : ℂ) / 2).im ^ 2 := by
          rw [pow_two, Complex.mul_re]
          ring
        rw [hexpandre, hr] at hre
        have hsum : (((P ^ 2 - 4 * Q : ℤ) : ℂ) / 4).re +
            (α - (P : ℂ) / 2).im ^ 2 = 0 := by linear_combination -hre
        have hXneg : (α - (P : ℂ) / 2).im ^ 2 < 0 := by
          have h1 : (α - (P : ℂ) / 2).im ^ 2 =
              -((((P ^ 2 - 4 * Q : ℤ) : ℂ) / 4).re) := by linear_combination hsum
          rw [h1]
          exact neg_lt_zero.mpr hDre
        have hnonneg : (0 : ℝ) ≤ (α - (P : ℂ) / 2).im ^ 2 := sq_nonneg _
        exact absurd hXneg (not_lt_of_ge hnonneg)
    · exact h
  have hαim : α.im = 0 := by
    have hsub : α - (P : ℂ) / 2 + (P : ℂ) / 2 = α := by ring
    have hcongr := congrArg Complex.im hsub
    rw [Complex.add_im, hzim] at hcongr
    have hPim : ((P : ℂ) / 2).im = 0 := by simp
    rw [hPim, zero_add] at hcongr
    exact hcongr.symm
  have hβim : β.im = 0 := by
    have hcongr := congrArg Complex.im hadd
    rw [Complex.add_im, hαim] at hcongr
    have hPim0 : (P : ℂ).im = 0 := by simp
    rw [hPim0] at hcongr
    simpa using hcongr
  have hαeq : ((α.re : ℝ) : ℂ) = α := by
    rw [Complex.ext_iff]
    simp [Complex.ofReal_re, Complex.ofReal_im, hαim]
  have hβeq : ((β.re : ℝ) : ℂ) = β := by
    rw [Complex.ext_iff]
    simp [Complex.ofReal_re, Complex.ofReal_im, hβim]
  have hteq : ((α.re / β.re : ℝ) : ℂ) = α / β := by
    rw [Complex.ofReal_div, hαeq, hβeq]
  obtain ⟨n, hn0, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have htn : (α.re / β.re) ^ n = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, hteq, hpow]
    simp
  have habs1 : |α.re / β.re| = 1 := by
    have h1 : |α.re / β.re| ^ n = 1 := by
      rw [← abs_pow, htn, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn0.ne').mp h1
  have hsq1 : (α.re / β.re) ^ 2 = 1 := by
    rw [← sq_abs, habs1, one_pow]
  have hpm := sq_eq_one_iff.mp hsq1
  rcases hpm with h1 | hneg
  · have hβre : β.re ≠ 0 := by
      intro hz
      apply hβ
      rw [← hβeq, hz]
      simp
    have hre_eq : α.re = β.re := by
      have h := congrArg (· * β.re) h1
      rw [div_mul_cancel₀ _ hβre, one_mul] at h
      exact h
    have hαβ : α = β := by rw [← hαeq, ← hβeq, hre_eq]
    have hD0 : P ^ 2 - 4 * Q = 0 := by
      have hcalc : ((P ^ 2 - 4 * Q : ℤ) : ℂ) = (α - β) ^ 2 := by
        have e1 : ((P ^ 2 - 4 * Q : ℤ) : ℂ) = (P : ℂ) ^ 2 - 4 * (Q : ℂ) := by simp
        rw [e1]
        have e2 : (α - β) ^ 2 = (α + β) ^ 2 - 4 * (α * β) := by ring
        rw [e2, hadd, hmul]
      rw [hαβ, sub_self, zero_pow two_ne_zero] at hcalc
      exact_mod_cast hcalc
    omega
  · have hdivneg : α / β = -1 := by
      have h1c := congrArg Complex.ofReal hneg
      rw [hteq] at h1c
      simpa using h1c
    have hadd0 : α + β = 0 := by
      have hmulβ := congrArg (· * β) hdivneg
      rw [div_mul_cancel₀ _ hβ] at hmulβ
      linear_combination hmulβ
    have hP0 : P = 0 := by
      have hPc : (P : ℂ) = 0 := by
        rw [← hadd]
        exact hadd0
      exact_mod_cast hPc
    exact hP hP0

/-- Test parameters `(P, Q) = (3, -1)`. -/
private def params3neg1 : LucasSequenceParams where
  p := 3
  q := -1
  q_ne_zero := by decide

/-- Test parameters `(P, Q) = (5, 1)`. -/
private def params51 : LucasSequenceParams where
  p := 5
  q := 1
  q_ne_zero := by decide

/-- Test parameters `(P, Q) = (3, 1)`. -/
private def params31 : LucasSequenceParams where
  p := 3
  q := 1
  q_ne_zero := by decide

/-- Test parameters `(P, Q) = (-4, 3)`. -/
private def paramsNeg43 : LucasSequenceParams where
  p := -4
  q := 3
  q_ne_zero := by decide

private theorem fib_nondeg :
    IsNondegenerateLucasPair fibonacciLucasParams.p fibonacciLucasParams.q := by
  change IsNondegenerateLucasPair 1 (-1)
  apply isNondegenerate_of_pos_disc
  · decide
  · norm_num
  · norm_num

private theorem params3neg1_nondeg :
    IsNondegenerateLucasPair params3neg1.p params3neg1.q := by
  change IsNondegenerateLucasPair 3 (-1)
  apply isNondegenerate_of_pos_disc
  · decide
  · norm_num
  · norm_num

private theorem params51_nondeg :
    IsNondegenerateLucasPair params51.p params51.q := by
  change IsNondegenerateLucasPair 5 1
  apply isNondegenerate_of_pos_disc
  · decide
  · norm_num
  · norm_num

private theorem params31_nondeg :
    IsNondegenerateLucasPair params31.p params31.q := by
  change IsNondegenerateLucasPair 3 1
  apply isNondegenerate_of_pos_disc
  · decide
  · norm_num
  · norm_num

private theorem paramsNeg43_nondeg :
    IsNondegenerateLucasPair paramsNeg43.p paramsNeg43.q := by
  change IsNondegenerateLucasPair (-4) 3
  apply isNondegenerate_of_pos_disc
  · decide
  · norm_num
  · norm_num

/-- The Fibonacci period quotient at `5` divides `4` (with `π = 20` and `ρ = 5`). -/
theorem fib_quotient_dvd_four :
    lucasURestrictedPeriod fibonacciLucasParams 5 ∣ lucasUPeriod fibonacciLucasParams 5 ∧
    lucasUPeriod fibonacciLucasParams 5 / lucasURestrictedPeriod fibonacciLucasParams 5 ∣ 4 := by
  have h := (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet fibonacciLucasParams
    fib_nondeg (Or.inl rfl)).1 5 (by decide) (by decide)
  exact ⟨h.1, h.2.1 rfl⟩

/-- The period quotient at `5` for `(P, Q) = (5, 1)` divides `2` (with `π = 4` and `ρ = 2`). -/
theorem five_one_quotient_dvd_two :
    lucasURestrictedPeriod params51 5 ∣ lucasUPeriod params51 5 ∧
    lucasUPeriod params51 5 / lucasURestrictedPeriod params51 5 ∣ 2 := by
  have h := (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet params51
    params51_nondeg (Or.inr (Or.inl rfl))).1 5 (by decide) (by decide)
  exact ⟨h.1, h.2.2 (by decide)⟩

/-- The period quotient at `11` for `(P, Q) = (-4, 3)` divides `2` (with `π = 10` and
`ρ = 5`). -/
theorem neg_four_three_quotient_dvd_two :
    lucasURestrictedPeriod paramsNeg43 11 ∣ lucasUPeriod paramsNeg43 11 ∧
    lucasUPeriod paramsNeg43 11 / lucasURestrictedPeriod paramsNeg43 11 ∣ 2 := by
  have hQodd : Odd paramsNeg43.q := ⟨1, rfl⟩
  have h := (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet paramsNeg43
    paramsNeg43_nondeg (Or.inr (Or.inr ⟨hQodd, rfl⟩))).1 11 (by decide) (by decide)
  exact ⟨h.1, h.2.2 (by decide)⟩

/-- `1` is a seed for the Fibonacci sequence. -/
theorem fib_seed_one : 1 ∈ lucasPeriodSet fibonacciLucasParams :=
  (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet fibonacciLucasParams
    fib_nondeg (Or.inl rfl)).2 1 (Or.inl rfl)

/-- `6` is a seed for `(P, Q) = (3, -1)`. -/
theorem three_neg_one_seed_six : 6 ∈ lucasPeriodSet params3neg1 := by
  have hP3 : params3neg1.p ≡ 3 [ZMOD 6] := by decide
  exact (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet params3neg1
    params3neg1_nondeg (Or.inl rfl)).2 6 (Or.inr (Or.inl ⟨Or.inl ⟨hP3, rfl⟩, rfl⟩))

/-- `6` is a seed for `(P, Q) = (5, 1)`. -/
theorem five_one_seed_six : 6 ∈ lucasPeriodSet params51 := by
  have hPm1 : params51.p ≡ -1 [ZMOD 6] := by decide
  exact (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet params51
    params51_nondeg (Or.inr (Or.inl rfl))).2 6
    (Or.inr (Or.inl ⟨Or.inr ⟨Or.inr hPm1, rfl⟩, rfl⟩))

/-- `24` is a seed for the Fibonacci sequence. -/
theorem fib_seed_twentyfour : 24 ∈ lucasPeriodSet fibonacciLucasParams := by
  have hP1 : fibonacciLucasParams.p ≡ 1 [ZMOD 6] := by decide
  exact (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet fibonacciLucasParams
    fib_nondeg (Or.inl rfl)).2 24 (Or.inr (Or.inr (Or.inl ⟨Or.inl hP1, rfl, rfl⟩)))

/-- `12` is a seed for `(P, Q) = (3, 1)`. -/
theorem three_one_seed_twelve : 12 ∈ lucasPeriodSet params31 := by
  have hP3 : params31.p ≡ 3 [ZMOD 6] := by decide
  exact (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet params31
    params31_nondeg (Or.inr (Or.inl rfl))).2 12
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨hP3, rfl, rfl⟩))))

/-- `2` is a seed for `(P, Q) = (-4, 3)`. -/
theorem neg_four_three_seed_two : 2 ∈ lucasPeriodSet paramsNeg43 := by
  have hQodd : Odd paramsNeg43.q := ⟨1, rfl⟩
  exact (lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet paramsNeg43
    paramsNeg43_nondeg (Or.inr (Or.inr ⟨hQodd, rfl⟩))).2 2
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨hQodd, rfl, rfl⟩))))

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodQuotientDvdAndSeedMemLucasPeriodSet
