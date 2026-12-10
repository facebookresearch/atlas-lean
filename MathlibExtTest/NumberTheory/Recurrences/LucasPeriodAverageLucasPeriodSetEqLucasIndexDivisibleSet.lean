/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetEqLucasIndexDivisibleSet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Tests for equality of the Lucas period and index-divisible sets

Nondegenerate pairs with `P = Q + 1` exercise both membership directions at odd and
even indices, exclusion of a coprime candidate, and the positivity and coprimality conditions.
The modulus one is also a member.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 4.2.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetEqLucasIndexDivisibleSet

open MetaMathlibExt

private theorem nondegenerate (params : LucasSequenceParams)
    (hp : params.p = params.q + 1) (hq : 1 < params.q) :
    IsNondegenerateLucasPair params.p params.q := by
  have hnot : ¬ IsOfFinOrder (params.q : ℂ) := by
    intro h
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have hi : params.q ^ n = 1 := by exact_mod_cast hpow
    have hgt := one_lt_pow₀ hq hn.ne'
    omega
  refine ⟨params.q_ne_zero, fun α β hs hm => ?_⟩
  have hs' : α + β = (params.q : ℂ) + 1 := by rw [hp] at hs; simpa using hs
  have hr : (α - params.q) * (α - 1) = 0 := by linear_combination α * hs' - hm
  rcases mul_eq_zero.mp hr with h | h
  · have ha : α = params.q := sub_eq_zero.mp h
    have hb : β = 1 := by rw [ha] at hs'; linear_combination hs'
    simpa only [ha, hb, div_one] using hnot
  · have ha : α = 1 := sub_eq_zero.mp h
    have hb : β = params.q := by rw [ha] at hs'; linear_combination hs'
    rw [ha, hb, one_div]
    intro hf
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    apply hnot
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨n, hn, by simpa only [inv_pow, inv_eq_one] using hpow⟩

private def oddParams : LucasSequenceParams := ⟨5, 4, by decide⟩
private def evenParams : LucasSequenceParams := ⟨4, 3, by decide⟩
private def excludedParams : LucasSequenceParams := ⟨3, 2, by decide⟩

private theorem odd_member : 3 ∈ lucasPeriodSet oddParams := by
  rw [lucasPeriodSet_eq_lucasIndexDivisibleSet oddParams
    (nondegenerate oddParams rfl (by decide)) rfl]
  norm_num [lucasIndexDivisibleSet, lucasU, oddParams, Int.isCoprime_iff_nat_coprime]

private theorem even_member : 2 ∈ lucasIndexDivisibleSet evenParams := by
  rw [← lucasPeriodSet_eq_lucasIndexDivisibleSet evenParams
    (nondegenerate evenParams rfl (by decide)) rfl]
  refine ⟨by decide, ?_, (lucasUPeriod_dvd_iff evenParams 2 2).mpr ?_⟩
  · norm_num [evenParams, Int.isCoprime_iff_nat_coprime]
  · norm_num [lucasU, evenParams]

private theorem excluded_coprime :
    IsCoprime (3 : ℤ) excludedParams.q ∧ 3 ∉ lucasPeriodSet excludedParams := by
  constructor
  · norm_num [excludedParams, Int.isCoprime_iff_nat_coprime]
  · rw [lucasPeriodSet_eq_lucasIndexDivisibleSet excludedParams
      (nondegenerate excludedParams rfl (by decide)) rfl]
    norm_num [lucasIndexDivisibleSet, lucasU, excludedParams,
      Int.isCoprime_iff_nat_coprime]

private theorem one_member : 1 ∈ lucasPeriodSet oddParams := by
  rw [lucasPeriodSet_eq_lucasIndexDivisibleSet oddParams
    (nondegenerate oddParams rfl (by decide)) rfl]
  norm_num [lucasIndexDivisibleSet, lucasU, oddParams, Int.isCoprime_iff_nat_coprime]

private theorem zero_excluded : 0 ∉ lucasPeriodSet oddParams := by
  rw [lucasPeriodSet_eq_lucasIndexDivisibleSet oddParams
    (nondegenerate oddParams rfl (by decide)) rfl]
  simp [lucasIndexDivisibleSet]

private theorem noncoprime_excluded : 2 ∉ lucasPeriodSet oddParams := by
  rw [lucasPeriodSet_eq_lucasIndexDivisibleSet oddParams
    (nondegenerate oddParams rfl (by decide)) rfl]
  norm_num [lucasIndexDivisibleSet, oddParams, Int.isCoprime_iff_nat_coprime]

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetEqLucasIndexDivisibleSet
