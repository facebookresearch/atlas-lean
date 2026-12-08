/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ListRecovery
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-! # Tests for list recovery -/

namespace Cslib.CodingTheory

open Finset

private def binaryCode : Finset (Fin 2 → Bool) := univ
private def falseLists : Fin 2 → Finset Bool := fun _ => {false}

-- Of the four binary words of length two, only 00 matches both lists.
example : (binaryCode.filter fun c => ∀ i, c i ∈ falseLists i).card = 1 := by
  decide +kernel

-- For arbitrary lists of size at most one, two fully agreeing words must agree with each other.
example : IsListRecoverable binaryCode 0 1 1 := by
  apply (isListRecoverable_zero_iff _ _ _).mpr
  intro S hS
  apply card_le_one_iff.mpr
  intro c c' hc hc'
  simp only [mem_filter] at hc hc'
  funext i
  exact (card_le_one_iff.mp (hS i)) (hc.2 i) (hc'.2 i)

-- At agreement threshold one, only 11 is excluded, so the list has size three.
private theorem halfCount :
    (binaryCode.filter fun c => 1 ≤ (univ.filter fun i => c i ∈ falseLists i).card).card = 3 := by
  decide +kernel

example :
    (binaryCode.filter fun c => ∀ i,
      c i ∈ (fun j : Fin 2 => if j = 0 then (∅ : Finset Bool) else {false}) i).card
      = 0 := by
  decide +kernel

-- Client of the real-threshold predicate: singleton inputs can require a list larger than two.
example : ¬ IsListRecoverable binaryCode (1 / 2) 1 2 := by
  intro h
  have hh := (isListRecoverable_iff_ceil _ _ _ _).mp h falseLists (fun _ => by simp [falseLists])
  have ht : ⌈(1 - (1 / 2 : ℝ)) * (Fintype.card (Fin 2) : ℝ)⌉₊ = 1 := by
    rw [Fintype.card_fin]
    have : (1 - (1 / 2 : ℝ)) * (2 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    simp only [Nat.cast_ofNat, this, Nat.ceil_natCast]
  rw [ht, halfCount] at hh
  exact (by decide : ¬ 3 ≤ 2) hh

-- An empty word agrees at every coordinate; the bound must count it even for empty lists.
example : ¬ IsListRecoverable ({(Fin.elim0 : Fin 0 → Bool)} : Finset _) 0 0 0 := by
  intro h
  have hh := (isListRecoverable_zero_iff _ _ _).mp h (fun _ => ∅) (fun _ => by simp)
  norm_num [Fin.forall_fin_zero] at hh

end Cslib.CodingTheory
