/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicPeriodFour
import MathlibExt.NumberTheory.Recurrences.LucasPeriodPowersOfTwo
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
import Mathlib.Tactic.NormNum

/-! # Concrete returns and sums for $U(4,1)$ -/

open MetaMathlibExt

private abbrev params : LucasSequenceParams := ⟨4, 1, by decide⟩

-- This is the recurrence law specialized to (4, 1); no definition of a Lucas term is reduced.
private theorem step (n : ℕ) :
    lucasU params (n + 2) = 4 * lucasU params (n + 1) - lucasU params n := by
  simpa only [one_mul] using lucasU_add_two params n

private theorem sumStep (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 (n + 1), f i) = (∑ i ∈ Finset.Icc 1 n, f i) + f (n + 1) := by
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

-- Check the mod-2 return, the mod-8 base return, and one lift to mod 16 directly.
example : lucasUPeriod params 2 ∣ 2 ∧ lucasUPeriod params 8 ∣ 4 ∧ lucasUPeriod params 16 ∣ 8 := by
  refine ⟨(lucasUPeriod_dvd_iff params 2 2).mpr ?_, (lucasUPeriod_dvd_iff params 8 4).mpr ?_,
    (lucasUPeriod_dvd_iff params 16 8).mpr ?_⟩ <;>
    norm_num [step 7, step 6, step 5, step 4, step 3, step 2, step 1, step 0,
      lucasU_zero, lucasU_one]

private theorem sumTwo : (∑ i ∈ Finset.Icc 1 2, lucasU params i) = 5 := by
  norm_num [sumStep _ 1, sumStep _ 0, step 0, lucasU_zero, lucasU_one]

private theorem sumFour : (∑ i ∈ Finset.Icc 1 4, lucasU params i) = 76 := by
  norm_num [sumStep _ 3, sumStep _ 2, sumTwo, step 2, step 1, step 0, lucasU_zero, lucasU_one]

-- The two even candidates are distinguished by their sums, not by failure to return.
example : 2 ∉ lucasAverageSet params ∧ 4 ∈ lucasAverageSet params := by
  constructor
  · intro h
    have hd := ((mem_lucasAverageSet_iff_return_and_dvd_sum params 2).mp h).2.2.2.2
    norm_num [sumTwo] at hd
  · refine (mem_lucasAverageSet_iff_return_and_dvd_sum params 4).mpr
      ⟨by decide, ⟨0, 1, by decide⟩, ?_, ?_, ?_⟩ <;>
      norm_num [sumFour, step 3, step 2, step 1, step 0, lucasU_zero, lucasU_one]

-- A length divisible by four but not by eight, and not a power of two.
example : 4 ∣ (12 : ℕ) ∧ ¬ 8 ∣ (12 : ℕ) ∧
    (4 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 12, lucasU params i := by
  have hsum : (∑ i ∈ Finset.Icc 1 12, lucasU params i) = 2878980 := by
    norm_num [sumStep _ 11, sumStep _ 10, sumStep _ 9, sumStep _ 8, sumStep _ 7, sumStep _ 6,
      sumStep _ 5, sumStep _ 4, sumFour, step 10, step 9, step 8, step 7, step 6, step 5, step 4,
      step 3, step 2, step 1, step 0, lucasU_zero, lucasU_one]
  norm_num [hsum]

-- The two independent Lucas sums determine integrality for arbitrary initial data.
example : lucasAllAveragesIntegral params 4 := by
  have hshift : (∑ i ∈ Finset.Icc 1 4, lucasU params (i + 1)) = 284 := by
    norm_num [sumStep _ 3, sumStep _ 2, sumStep _ 1, sumStep _ 0,
      step 3, step 2, step 1, step 0, lucasU_zero, lucasU_one]
  exact (lucasAllAveragesIntegral_iff_dvd_lucas_sums params 4).mpr
    ⟨by norm_num [sumFour], by norm_num [hshift]⟩

-- Exercise the promoted low-index formulas and shared lift separately from the checks above.
example : lucasU params 2 = 4 ∧ lucasU params 3 = 15 := by
  norm_num [lucasU_two, lucasU_three, params]

example : (16 : ℤ) ∣ lucasU params 8 ∧ (16 : ℤ) ∣ lucasU params 9 - 1 := by
  have hreturn : (2 : ℤ) ^ 3 ∣ lucasU params 4 ∧ (2 : ℤ) ^ 3 ∣ lucasU params 5 - 1 := by
    norm_num [step 3, step 2, step 1, step 0, lucasU_zero, lucasU_one]
  exact lucasU_double_return_two_pow params ⟨2, by decide⟩ (n := 4) (k := 2) hreturn

-- Client of the new theorem, in addition to the independent arithmetic checks above.
example (hnd : IsNondegenerateLucasPair params.p params.q) :
    IsLeast {x | 2 ∣ x ∧ x ∈ lucasAverageSet params} 4 ∧
    IsLeast {x | 2 ∣ x ∧ x ∈ lucasPeriodSet params} 2 ∧
    IsLeast {x | 8 ∣ x ∧ x ∈ lucasAverageSet params} 8 ∧
    IsLeast {x | 8 ∣ x ∧ x ∈ lucasPeriodSet params} 8 ∧ lucasAllAveragesIntegral params 8 := by
  obtain ⟨-, -, h₂avg, h₂per, hpow⟩ :=
    lucasAverageSet_two_pow_of_p_zero_mod_four params hnd (by decide) (by decide)
  exact ⟨h₂avg, h₂per, hpow 3 (by decide)⟩
