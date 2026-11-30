/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ShortEgyptianFractions.DenominatorComputations

open scoped BigOperators

namespace LeastMissingDenominatorTest

open EgyptianFraction

-- No coordinate supplies a denominator at length zero. At length one the reciprocal
-- equation forces the sole denominator to be 1, which is not recorded.
private theorem denominators_zero : exactExpansionDenominators 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦ ?_
  obtain ⟨_, _, _, _, _, i, _⟩ := mem_exactExpansionDenominators_iff.mp hm
  exact i.elim0

private theorem denominators_one : exactExpansionDenominators 1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦ ?_
  obtain ⟨hm', a, _, _, hsum, i, rfl⟩ := mem_exactExpansionDenominators_iff.mp hm
  have hrecip : (1 : ℚ) / a 0 = 1 := by simpa using hsum
  have hcast : (a 0 : ℚ) = 1 := by simpa [one_div] using hrecip
  have ha : a 0 = 1 := by exact_mod_cast hcast
  rw [Fin.eq_zero i, ha] at hm'
  omega

-- The exact first gap at lengths zero and one is 2.
example : leastMissingDenominator 0 = 2 := by
  apply leastMissingDenominator_eq_of_gap (by decide) <;> simp [denominators_zero]

example : leastMissingDenominator 1 = 2 := by
  apply leastMissingDenominator_eq_of_gap (by decide) <;> simp [denominators_one]

private theorem three_term_denominators {a : Fin 3 → ℕ} (hfirst : 1 ≤ a 0)
    (hmono : StrictMono a) (hsum : (∑ i, (1 : ℚ) / a i) = 1) :
    a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 6 := by
  have h01 := hmono (show (0 : Fin 3) < 1 by decide)
  have h12 := hmono (show (1 : Fin 3) < 2 by decide)
  rw [Fin.sum_univ_three] at hsum
  have hrecip (i : Fin 3) {n : ℕ} (hn : 0 < n) (h : n ≤ a i) : (1 : ℚ) / a i ≤ 1 / n :=
    one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast h)
  have h0 : a 0 = 2 := by
    have hge : 2 ≤ a 0 := by
      by_contra! hlt
      have ha : a 0 = 1 := by omega
      have h1 : 0 < (1 : ℚ) / a 1 := div_pos one_pos (by exact_mod_cast (show 0 < a 1 by omega))
      have h2 : 0 < (1 : ℚ) / a 2 := div_pos one_pos (by exact_mod_cast (show 0 < a 2 by omega))
      rw [ha, Nat.cast_one, div_one] at hsum
      linarith only [h1, h2, hsum]
    suffices a 0 ≤ 2 by omega
    by_contra! hlt
    have h0' := hrecip 0 (n := 3) (by decide) (by omega)
    have h1' := hrecip 1 (n := 4) (by decide) (by omega)
    have h2' := hrecip 2 (n := 5) (by decide) (by omega)
    linarith
  have h1 : a 1 = 3 := by
    suffices a 1 ≤ 3 by omega
    by_contra! hlt
    have h1' := hrecip 1 (n := 4) (by decide) (by omega)
    have h2' := hrecip 2 (n := 5) (by decide) (by omega)
    rw [h0] at hsum
    linarith
  have h2 : (1 : ℚ) / a 2 = 1 / 6 := by
    rw [h0, h1] at hsum
    linarith
  have ha2 : (a 2 : ℚ) = 6 := by simpa only [one_div, inv_inj] using h2
  exact ⟨h0, h1, by exact_mod_cast ha2⟩

-- Directly exhibit (2, 3, 6) and use strict increase and the reciprocal equation
-- to rule out every other tuple. In particular 2 and 3 occur but 4 does not.
example : exactExpansionDenominators 3 = {2, 3, 6} ∧ (exactExpansionDenominators 3).Finite ∧
    leastMissingDenominator 3 = 4 ∧ 4 ≤ 1 + (3 : ℕ) ^ (2 ^ (3 - 1)) := by
  have hset : exactExpansionDenominators 3 = {2, 3, 6} := by
    ext m
    rw [mem_exactExpansionDenominators_iff]
    constructor
    · rintro ⟨_, a, hmono, hfirst, hsum, i, rfl⟩
      obtain ⟨h0, h1, h2⟩ := three_term_denominators (hfirst (by decide)) hmono hsum
      fin_cases i <;> simp [h0, h1, h2]
    · intro hm
      have hsum : (∑ i : Fin 3, (1 : ℚ) / (![2, 3, 6] : Fin 3 → ℕ) i) = 1 := by
        norm_num [Fin.sum_univ_succ]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨by decide, ![2, 3, 6], by decide, fun _ ↦ (show 1 ≤ (2 : ℕ) by decide), hsum, 0, rfl⟩
      · exact ⟨by decide, ![2, 3, 6], by decide, fun _ ↦ (show 1 ≤ (2 : ℕ) by decide), hsum, 1, rfl⟩
      · exact ⟨by decide, ![2, 3, 6], by decide, fun _ ↦ (show 1 ≤ (2 : ℕ) by decide), hsum, 2, rfl⟩
  refine ⟨hset, by simp [hset], ?_, by decide⟩
  apply leastMissingDenominator_eq_of_gap (by decide)
  · simp [hset]
  · rw [hset]
    rintro m ⟨hm, hlt⟩
    have hm' : m = 2 ∨ m = 3 := by omega
    rcases hm' with rfl | rfl <;> simp

-- Separate clients use the headline theorem at zero and at positive length.
example : (Set.Ici 2 \ exactExpansionDenominators 0).Nonempty ∧
    2 ≤ leastMissingDenominator 0 ∧ leastMissingDenominator 0 ∉ exactExpansionDenominators 0 := by
  obtain ⟨_, hmissing, hge, hnot, _, _⟩ := least_missing_denominator_spec 0
  exact ⟨hmissing, hge, hnot⟩

example : leastMissingDenominator 3 ≤ 82 := by
  obtain ⟨_, _, _, _, _, hbound⟩ := least_missing_denominator_spec 3
  exact hbound (by decide)

end LeastMissingDenominatorTest
