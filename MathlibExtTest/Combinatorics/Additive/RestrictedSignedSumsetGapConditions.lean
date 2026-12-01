/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetGapConditions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

-- Independently enumerate coefficients for {1, 2, 3, 4}: there are witnesses for
-- all nineteen integers between -9 and 9, not just the seventeen the theorem guarantees.
example : 19 ≤ (restrictedSignedSumset 3 ({1, 2, 3, 4} : Finset ℤ)).card := by
  let sign (i : Fin 3) : ℤ := (i.val : ℤ) - 1
  have hsign (i : Fin 3) : sign i = -1 ∨ sign i = 0 ∨ sign i = 1 := by
    fin_cases i <;> decide
  have hw : ∀ x ∈ Icc (-9 : ℤ) 9, ∃ i j k l : Fin 3,
      |sign i| + |sign j| + |sign k| + |sign l| = 3 ∧
        x = sign i + sign j * 2 + sign k * 3 + sign l * 4 := by decide
  have hsub : Icc (-9 : ℤ) 9 ⊆ restrictedSignedSumset 3 {1, 2, 3, 4} := by
    intro x hx
    obtain ⟨i, j, k, l, hcard, hsum⟩ := hw x hx
    let c (y : ℤ) := if y = 1 then sign i else if y = 2 then sign j else
      if y = 3 then sign k else sign l
    refine (mem_restrictedSignedSumset_iff _ _ _).mpr ⟨c, ?_, ?_, ?_⟩
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> norm_num [c] <;> apply hsign
    · norm_num [c, sum_insert, add_assoc] at hcard ⊢
      exact hcard
    · norm_num [c, sum_insert, add_assoc] at hsum ⊢
      exact hsum
  simpa [Int.card_Icc] using card_le_card hsub

-- Client: two later gaps of different sizes, both strictly greater than half the first gap.
example : (26 : ℤ) ≤ ((restrictedSignedSumset 4
    (orderedFinset (![2, 5, 7, 9, 12] : Fin 5 → ℤ))).card : ℤ) := by
  let a : Fin 5 → ℤ := ![2, 5, 7, 9, 12]
  change (26 : ℤ) ≤ ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ)
  have ha : StrictMono a := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hp (i : Fin 5) : 0 < a i := by fin_cases i <;> decide
  have hfirst : a 2 - a 1 < 2 * a 0 := by decide
  have h : ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥
      ((4 + 1 : ℕ) : ℤ) ^ 2 + 1 := by
    apply card_restrictedSignedSumset_ge_of_gap_conditions 4 (by decide) a ha hp hfirst
    intro i
    fin_cases i <;> decide
  exact h
