/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity

open MetaMathlibExt

private theorem smoothTwo : smoothWords 2 = {![1, 1], ![1, 2]} := by
  ext w
  rw [mem_smoothWords_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hfirst, hstep⟩
    have h0 := hfirst 0 rfl
    have h1 := (hstep 0 1 rfl).1
    obtain h | h : w 1 = 1 ∨ w 1 = 2 := by have := hp 1; omega
    · left
      funext i
      fin_cases i <;> assumption
    · right
      funext i
      fin_cases i <;> assumption
  · rintro (rfl | rfl) <;> decide

private theorem smoothThree : smoothWords 3 =
    {![1, 1, 1], ![1, 1, 2], ![1, 2, 1], ![1, 2, 2], ![1, 2, 3]} := by
  ext w
  rw [mem_smoothWords_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hfirst, hstep⟩
    have h0 := hfirst 0 rfl
    have h1 := (hstep 0 1 rfl).1
    have h2 := (hstep 1 2 rfl).1
    have he (v : Fin 3 → ℕ) (hv0 : w 0 = v 0) (hv1 : w 1 = v 1) (hv2 : w 2 = v 2) :
        w = v := by
      funext i
      fin_cases i <;> assumption
    have hcases : (w 1 = 1 ∧ w 2 = 1) ∨ (w 1 = 1 ∧ w 2 = 2) ∨
        (w 1 = 2 ∧ w 2 = 1) ∨ (w 1 = 2 ∧ w 2 = 2) ∨ (w 1 = 2 ∧ w 2 = 3) := by
      have := hp 1
      have := hp 2
      omega
    rcases hcases with h | h | h | h | h
    · exact Or.inl (he _ h0 h.1 h.2)
    · exact Or.inr (Or.inl (he _ h0 h.1 h.2))
    · exact Or.inr (Or.inr (Or.inl (he _ h0 h.1 h.2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (he _ h0 h.1 h.2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (he _ h0 h.1 h.2))))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem cap111 : wordCapacity ![1, 1, 1] = 0 := by
  rw [wordCapacity_eq_zero_iff]
  decide

private theorem cap121 : wordCapacity ![1, 2, 1] = 0 := by
  rw [wordCapacity_eq_zero_iff]
  decide

private theorem cap123 : wordCapacity ![1, 2, 3] = 0 := by
  rw [wordCapacity_eq_zero_iff]
  decide

-- Only (1,2,3) reaches 3, and it also has maximum 3.
example : smoothCapacityDist 3 3 = 1 := by
  rw [smoothCapacityDist_succ 2 3, smoothThree]
  rw [show ({![1, 1, 1], ![1, 1, 2], ![1, 2, 1], ![1, 2, 2], ![1, 2, 3]} :
    Finset (Fin 3 → ℕ)).filter (fun w => w (Fin.last 2) = 3) = {![1, 2, 3]} by decide]
  simp [capacityDist_eq_sum, cap123]

example : smoothMaxEndCapacityDist 3 3 = 1 := by
  rw [smoothMaxEndCapacityDist_succ 2 3, smoothThree]
  rw [show ({![1, 1, 1], ![1, 1, 2], ![1, 2, 1], ![1, 2, 2], ![1, 2, 3]} :
    Finset (Fin 3 → ℕ)).filter (fun w => w (Fin.last 2) = 3 ∧ ∀ j, w j ≤ 3) =
      {![1, 2, 3]} by decide]
  simp [capacityDist_eq_sum, cap123]

-- Of the two words ending in 1, only (1,1,1) has maximum 1.
example : smoothMaxEndCapacityDist 3 1 = 1 := by
  rw [smoothMaxEndCapacityDist_succ 2 1, smoothThree]
  rw [show ({![1, 1, 1], ![1, 1, 2], ![1, 2, 1], ![1, 2, 2], ![1, 2, 3]} :
    Finset (Fin 3 → ℕ)).filter (fun w => w (Fin.last 2) = 1 ∧ ∀ j, w j ≤ 1) =
      {![1, 1, 1]} by decide]
  simp [capacityDist_eq_sum, cap111]

-- Compute the two sides separately: the two length-3 words have zero capacity,
-- and there is one length-2 word of zero capacity for each last letter.
example : smoothCapacityDist 3 1 = smoothCapacityDist 2 1 + smoothCapacityDist 2 2 := by
  rw [smoothCapacityDist_succ 2 1, smoothCapacityDist_succ 1 1, smoothCapacityDist_succ 1 2,
    smoothThree, smoothTwo]
  have h3 : ({![1, 1, 1], ![1, 1, 2], ![1, 2, 1], ![1, 2, 2], ![1, 2, 3]} :
      Finset (Fin 3 → ℕ)).filter (fun w => w (Fin.last 2) = 1) = {![1, 1, 1], ![1, 2, 1]} := by
    decide
  have h1 : ({![1, 1], ![1, 2]} : Finset (Fin 2 → ℕ)).filter (fun w => w (Fin.last 1) = 1) =
      {![1, 1]} := by decide
  have h2 : ({![1, 1], ![1, 2]} : Finset (Fin 2 → ℕ)).filter (fun w => w (Fin.last 1) = 2) =
      {![1, 2]} := by decide
  have h11 : wordCapacity ![1, 1] = 0 := (wordCapacity_eq_zero_iff _).mpr (by decide)
  have h12 : wordCapacity ![1, 2] = 0 := (wordCapacity_eq_zero_iff _).mpr (by decide)
  have hne : (![1, 1, 1] : Fin 3 → ℕ) ∉ ({![1, 2, 1]} : Finset (Fin 3 → ℕ)) := by decide
  rw [h3, h1, h2]
  simp [capacityDist_eq_sum, Finset.sum_insert hne, cap111, cap121, h11, h12]

example : smoothCapacityDist 4 1 = smoothCapacityDist 3 1 + smoothCapacityDist 3 2 :=
  (smoothCapacityDist_boundary 4 (by decide)).2.2.2 (by decide)
