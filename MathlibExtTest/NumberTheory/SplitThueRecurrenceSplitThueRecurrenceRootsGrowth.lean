/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SplitThueRecurrenceSplitThueRecurrenceRootsGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for growth of the roots of a split Thue family

The example family with `d = 3` exercises every case of
`MetaMathlibExt.splitThue_recurrence_roots_growth`: root growth, separation away from the
critical pair, and separation within the critical pair.
-/

namespace MathlibExtTest.NumberTheory.SplitThueRecurrenceSplitThueRecurrenceRootsGrowth

open MetaMathlibExt

private def exG : ℕ → ℕ → ℤ :=
  fun i n => if i = 1 then 3 ^ n else if i = 2 then 5 ^ n + 1 else 5 ^ n + 2 ^ n

private def exγ : ℕ → ℝ := fun i => if i = 1 then 3 else 5

private def exδ : ℕ → ℂ := fun i => if i = 2 then 1 else 2

private theorem exFam : IsSplitThueRecurrenceFamily 3 exG exγ exδ := by
  unfold exG exγ exδ
  refine ⟨le_rfl, fun i => if i = 1 then {3} else if i = 2 then {5, 1} else {5, 2},
    fun _ _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 1 ∨ i = 2 ∨ i = 3 := by simp only [Finset.mem_Icc] at hi; omega
    rcases this with rfl | rfl | rfl <;> refine ⟨fun _ _ => one_ne_zero, fun n => ?_⟩ <;>
      norm_num [Finset.sum_pair]
  · intro i hi
    have : i = 1 ∨ i = 2 ∨ i = 3 := by simp only [Finset.mem_Icc] at hi; omega
    rcases this with rfl | rfl | rfl <;> norm_num
  · norm_num
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 2 := by omega
    norm_num
  · norm_num
  · norm_num
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem exγ1 : 0 < exγ 1 := by norm_num [exγ]

-- Root growth at `i = 1` with dominant root `3`.
example (α : ℕ → ℕ → ℝ)
    (hα : ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 3,
      ∏ k ∈ Finset.Icc 1 3, (α n i - exG k n) = 1 ∧ |α n i - exG i n| < 1 / 2) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, c * 3 ^ n ≤ |α n 1| := by
  obtain ⟨c, hc, N, hN⟩ := splitThue_recurrence_roots_growth exFam exγ1 α hα
  refine ⟨c, hc, N, fun n hn => ?_⟩
  have h := (hN n hn 1 (by decide)).1
  have e1 : exγ 1 = 3 := rfl
  simpa [e1] using h

-- Separation away from the critical pair `{2, 3}`, at `(1, 2)` with rate `5 ^ n`.
example (α : ℕ → ℕ → ℝ)
    (hα : ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 3,
      ∏ k ∈ Finset.Icc 1 3, (α n i - exG k n) = 1 ∧ |α n i - exG i n| < 1 / 2) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N,
      c * 5 ^ n ≤ |α n 1 - α n 2| ∧ c * 5 ^ n ≤ |α n 1 - exG 2 n| := by
  obtain ⟨c, hc, N, hN⟩ := splitThue_recurrence_roots_growth exFam exγ1 α hα
  refine ⟨c, hc, N, fun n hn => ?_⟩
  have h := ((hN n hn 1 (by decide)).2 2 (by decide) (by decide)).2 (by decide)
  have e1 : exγ 1 = 3 := rfl
  have e2 : exγ 2 = 5 := rfl
  have hmax : max (3 : ℝ) 5 = 5 := by norm_num
  simpa [e1, e2, hmax] using h

-- Separation within the critical pair `{2, 3}` with rate `‖δ 3‖ ^ n = 2 ^ n`.
example (α : ℕ → ℕ → ℝ)
    (hα : ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Icc 1 3,
      ∏ k ∈ Finset.Icc 1 3, (α n i - exG k n) = 1 ∧ |α n i - exG i n| < 1 / 2) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N,
      c * 2 ^ n ≤ |α n 2 - α n 3| ∧ c * 2 ^ n ≤ |α n 2 - exG 3 n| := by
  obtain ⟨c, hc, N, hN⟩ := splitThue_recurrence_roots_growth exFam exγ1 α hα
  refine ⟨c, hc, N, fun n hn => ?_⟩
  have h := ((hN n hn 2 (by decide)).2 3 (by decide) (by decide)).1 (by decide)
  have eδ : exδ 3 = 2 := rfl
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  simpa [eδ, hn2] using h

end MathlibExtTest.NumberTheory.SplitThueRecurrenceSplitThueRecurrenceRootsGrowth
