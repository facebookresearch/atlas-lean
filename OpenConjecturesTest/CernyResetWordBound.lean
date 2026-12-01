/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import OpenConjectures.Combinatorics.CernyResetWordBound.Statement
import Mathlib.Data.Fintype.Card

/-! External source interfaces and concrete boundary checks. -/

namespace OpenConjecturesTest.CernyResetWordBound

open OpenConjectures.Combinatorics.CernyResetWordBound

/-- The image is a singleton exactly when every pair of states has equal image. -/
theorem reset_characterization {α σ : Type*} (M : DFA α σ) (w : List α) :
    IsSynchronizingWord M w ↔ ∀ q r : σ, M.evalFrom q w = M.evalFrom r w := by
  constructor
  · rintro ⟨p, hp⟩ q r
    rw [hp q, hp r]
  · intro h
    exact ⟨M.evalFrom M.start w, fun q => h q M.start⟩

/-- The presence of the start state makes the finite state count positive. -/
theorem state_count_positive {α σ : Type*} [Fintype σ] (M : DFA α σ) :
    0 < Fintype.card σ := by
  let : Nonempty σ := ⟨M.start⟩
  exact Fintype.card_pos

private def singletonDFA : DFA (Fin 0) (Fin 1) where
  step q _ := q
  start := 0
  accept := ∅

/-- An empty alphabet still admits the empty reset word on a single state, at bound zero. -/
theorem singleton_empty : IsSynchronizingWord singletonDFA [] ∧
    ([] : List (Fin 0)).length ≤ (Fintype.card (Fin 1) - 1) ^ 2 := by
  constructor
  · refine ⟨0, ?_⟩
    intro q
    exact Fin.eq_zero q
  · decide

private def resetDFA : DFA Bool Bool where
  step _ _ := false
  start := true
  accept := ∅

example : IsSynchronizingWord resetDFA [false] := by
  exact ⟨false, fun _ => rfl⟩
example : IsSynchronizing resetDFA := ⟨[false], ⟨false, fun _ => rfl⟩⟩
example : ¬ IsSynchronizingWord resetDFA [] := by
  rintro ⟨p, hp⟩
  have hf := hp false
  have ht := hp true
  simp [DFA.evalFrom] at hf ht
  simp_all

universe u v

/-- The source reset-word image condition and quadratic bound match the finite-alphabet interface. -/
theorem source_bound : conjecture.{u, v} ↔
    ∀ {α : Type u} {σ : Type v} [Fintype α] [Fintype σ] (M : DFA α σ),
    (∃ w : List α, ∀ q r : σ, M.evalFrom q w = M.evalFrom r w) →
      ∃ w : List α, (∀ q r : σ, M.evalFrom q w = M.evalFrom r w) ∧
        w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  constructor
  · intro h α σ _ _ M ⟨w, hw⟩
    obtain ⟨v, hv, hl⟩ := h M ⟨w, (reset_characterization M w).mpr hw⟩
    exact ⟨v, (reset_characterization M v).mp hv, hl⟩
  · intro h α σ _ _ M ⟨w, hw⟩
    obtain ⟨v, hv, hl⟩ := h M ⟨w, (reset_characterization M w).mp hw⟩
    exact ⟨v, (reset_characterization M v).mpr hv, hl⟩

end OpenConjecturesTest.CernyResetWordBound
