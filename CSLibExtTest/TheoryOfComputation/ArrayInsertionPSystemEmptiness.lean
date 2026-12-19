/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.ArrayInsertionPSystemEmptiness

/-! # Tests for array insertion P system emptiness -/

open Cslib.Decidability
open Cslib.Decidability.ArrayInsertionPSystem

namespace ArrayInsertionPSystemEmptinessTest

private def move : Rule := (([(0, some 0)], [(1, some 1)]), 0, some (some 1))

private def start : Configuration := (0, {(0, 0)})

private def stop : Configuration := (1, {(0, 0), (1, 1)})

private def sample (accept : Bool) : System :=
  (2, if accept then [0, 1] else [0], [0, 0], [(0, 0)], [move], 0)

private theorem sample_valid (accept : Bool) : WellFormed (sample accept) := by
  cases accept <;>
    simp [sample, WellFormed, parent, ValidArrayCells, move, ValidCells, domain, occupied, Routes]
  all_goals
    intro h hp hb
    have he : h = 1 := by omega
    subst h
    decide

private theorem sample_height (accept : Bool) : HeightAtMost 1 (sample accept) := by
  intro h hh
  change h < 2 at hh
  have he : h = 0 ∨ h = 1 := by omega
  rcases he with rfl | rfl <;> rfl

private theorem move_step (accept : Bool) : Step (sample accept) start stop := by
  refine ⟨move, List.mem_singleton_self _, rfl, ⟨⟨(0, 0), by simp [start]⟩, 0, ?_, ?_, ?_⟩,
    by decide, by decide, rfl, rfl⟩
  · intro c hc
    obtain rfl : c = (0, some 0) := List.mem_singleton.mp hc
    simp [start]
  · simp [move, domain, start]
  · simp [move, occupied, start, stop, translate_zero]

private theorem stop_halts (accept : Bool) : ¬∃ c, Step (sample accept) stop c := by
  rintro ⟨_, r, hr, hs, _, _⟩
  obtain rfl : r = move := List.mem_singleton.mp hr
  exact Nat.zero_ne_one hs

private theorem move_result {accept : Bool} {c : Configuration} (h : Step (sample accept) start c) :
    c = stop := by
  obtain ⟨r, hr, _, ⟨_, t, ht, _, ha⟩, hroute⟩ := h
  obtain rfl : r = move := List.mem_singleton.mp hr
  have ht' : (t + 0, 0) ∈ start.2 := ht (0, some 0) List.mem_cons_self
  have ht₀ : t = 0 := by simpa [start] using ht'
  apply Prod.ext hroute.2.2.2
  simpa [ht₀, move, occupied, start, stop, translate_zero, Finset.union_comm] using ha

private theorem sample_reached {accept : Bool} {c : Configuration}
    (h : Relation.ReflTransGen (Step (sample accept)) start c) : c = start ∨ c = stop := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    rcases ih with rfl | rfl
    · exact Or.inr (move_result hs)
    · exact False.elim (stop_halts accept ⟨_, hs⟩)

private theorem sample_nonempty : terminalLanguage (sample true) ≠ ∅ := by
  apply Set.nonempty_iff_ne_empty.mp
  refine ⟨Quotient.mk translationSetoid stop.2, stop, .single (move_step true), stop_halts true,
    ?_, rfl⟩
  rintro ⟨p, x⟩ hx
  simpa [sample, stop] using (show x = 0 ∨ x = 1 from by
    rcases Finset.mem_insert.mp hx with h | h
    · exact Or.inl (congrArg Prod.snd h)
    · exact Or.inr (congrArg Prod.snd (Finset.mem_singleton.mp h)))

private theorem sample_empty : terminalLanguage (sample false) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro a ⟨c, hr, halt, ht, _⟩
  change Relation.ReflTransGen (Step (sample false)) start c at hr
  rcases sample_reached hr with rfl | rfl
  · exact halt ⟨stop, move_step false⟩
  · have h := ht (1, 1) (by simp [stop])
    exact (by decide : (1 : ℕ) ∉ [0]) h

/-- The height-one specification forces opposite answers on systems that both insert and halt. -/
example (p : System → Prop)
    (h : ∀ s, WellFormed s → HeightAtMost 1 s → (p s ↔ terminalLanguage s = ∅)) :
    p (sample false) ∧ ¬p (sample true) :=
  ⟨(h _ (sample_valid false) (sample_height false)).mpr sample_empty,
    fun hp ↦ sample_nonempty ((h _ (sample_valid true) (sample_height true)).mp hp)⟩

/-- Every multistack decider makes some error on a valid system of height at most one. -/
example (p : System → Prop) (hp : TM2Decidable p) :
    ∃ s, WellFormed s ∧ HeightAtMost 1 s ∧
      ((p s ∧ terminalLanguage s ≠ ∅) ∨ (¬p s ∧ terminalLanguage s = ∅)) := by
  by_contra! h
  refine arrayInsertionPSystem_emptiness_undecidable 1 le_rfl ⟨p, hp, fun s hw hh ↦ ?_⟩
  have hn := h s hw hh
  refine ⟨hn.1, fun hempty ↦ ?_⟩
  by_contra hnp
  exact (hn.2 hnp).ne_empty hempty

end ArrayInsertionPSystemEmptinessTest
