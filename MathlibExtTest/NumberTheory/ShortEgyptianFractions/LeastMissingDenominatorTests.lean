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
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ShortEgyptianFractions.LeastMissingDenominator

open scoped BigOperators

namespace LeastMissingDenominatorTest

-- Independent inputs from the specification. Do not unfold the imported definitions.
private def denominators (k : ℕ) : Set ℕ :=
  {m | 2 ≤ m ∧ ∃ a : Fin k → ℕ, (∀ i, 0 < a i) ∧ StrictMono a ∧
    (∑ i, (1 : ℚ) / a i) = 1 ∧ ∃ i, a i = m}

-- No coordinate supplies a denominator at length zero. At length one the reciprocal
-- equation forces the sole denominator to be 1, which is not recorded.
private theorem denominators_zero : denominators 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro m ⟨_, _, _, _, _, i, _⟩
  exact i.elim0

private theorem denominators_one : denominators 1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro m ⟨hm, a, _, _, hsum, i, rfl⟩
  have hrecip : (1 : ℚ) / a 0 = 1 := by simpa using hsum
  have hcast : (a 0 : ℚ) = 1 := by simpa [one_div] using hrecip
  have ha : a 0 = 1 := by exact_mod_cast hcast
  rw [Fin.eq_zero i, ha] at hm
  omega

-- Thus the first missing denominator in each empty-set case is 2; for k = 1 the
-- upper bound is attained.
example : sInf (Set.Ici 2 \ denominators 0) = 2 ∧
    sInf (Set.Ici 2 \ denominators 1) = 1 + (1 : ℕ) ^ (2 ^ (1 - 1)) := by
  simp [denominators_zero, denominators_one, csInf_Ici]

private theorem three_term_denominators {a : Fin 3 → ℕ} (hpos : ∀ i, 0 < a i)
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
      have ha : a 0 = 1 := by have := hpos 0; omega
      have h1 : 0 < (1 : ℚ) / a 1 := div_pos one_pos (by exact_mod_cast hpos 1)
      have h2 : 0 < (1 : ℚ) / a 2 := div_pos one_pos (by exact_mod_cast hpos 2)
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
example : denominators 3 = {2, 3, 6} ∧ (denominators 3).Finite ∧
    sInf (Set.Ici 2 \ denominators 3) = 4 ∧ 4 ≤ 1 + (3 : ℕ) ^ (2 ^ (3 - 1)) := by
  have hset : denominators 3 = {2, 3, 6} := by
    ext m
    constructor
    · rintro ⟨_, a, hpos, hmono, hsum, i, rfl⟩
      obtain ⟨h0, h1, h2⟩ := three_term_denominators hpos hmono hsum
      fin_cases i <;> simp [h0, h1, h2]
    · intro hm
      have hsum : (∑ i : Fin 3, (1 : ℚ) / (![2, 3, 6] : Fin 3 → ℕ) i) = 1 := by
        norm_num [Fin.sum_univ_succ]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨by decide, ![2, 3, 6], by decide, by decide, hsum, 0, rfl⟩
      · exact ⟨by decide, ![2, 3, 6], by decide, by decide, hsum, 1, rfl⟩
      · exact ⟨by decide, ![2, 3, 6], by decide, by decide, hsum, 2, rfl⟩
  refine ⟨hset, ?_, ?_, by decide⟩
  · simp [hset]
  rw [hset]
  apply IsLeast.csInf_eq
  refine ⟨by simp, ?_⟩
  rintro m ⟨hm, hnot⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  exact show 4 ≤ m by have := Set.mem_Ici.mp hm; omega

open EgyptianFraction

-- Clients use the whole specification at zero and the numerical upper bound at length three.
example : (Set.Ici 2 \ exactExpansionDenominators 0).Nonempty ∧
    2 ≤ leastMissingDenominator 0 ∧ leastMissingDenominator 0 ∉ exactExpansionDenominators 0 := by
  obtain ⟨_, hmissing, hge, hnot, _, _⟩ := least_missing_denominator_spec 0
  exact ⟨hmissing, hge, hnot⟩

example : leastMissingDenominator 3 ≤ 82 := by
  obtain ⟨_, _, _, _, _, hbound⟩ := least_missing_denominator_spec 3
  exact hbound (by decide)

end LeastMissingDenominatorTest
