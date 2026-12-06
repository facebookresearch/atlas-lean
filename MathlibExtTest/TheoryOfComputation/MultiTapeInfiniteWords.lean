/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.TheoryOfComputation.MultiTapeInfiniteWords

/-!
# Tests for the separating automaton

The streams `10111…`, `100111…` and `1000…` exercise an odd finite zero run,
an even finite zero run and an infinite zero tail. The finite zero runs force
different initial transitions. A stream beginning `01` checks rejection and
supplies a witness that the state is not universal.
-/

@[expose] public section

namespace MathlibExtTest.TheoryOfComputation.MultiTapeInfiniteWords

open Cslib.MultiTapeInfiniteWordsWanted

private def oddZeros : ℕ → (Fin 1 → Bool) :=
  appendStream [fun _ => true] (fun n _ => decide (n ≠ 0))

private def evenZeros : ℕ → (Fin 1 → Bool) :=
  appendStream [fun _ => true] (fun n _ => decide (2 ≤ n))

private def infiniteZeros : ℕ → (Fin 1 → Bool) :=
  appendStream [fun _ => true] (fun _ _ => false)

example : IsAccepted separatingAutomaton () oddZeros :=
  universalPrefix_and_not_isUniversal_separatingAutomaton.1 _

example : IsAccepted separatingAutomaton () evenZeros :=
  universalPrefix_and_not_isUniversal_separatingAutomaton.1 _

example (t : ℕ → Unit × Unit × (Fin 1 → List Bool))
    (hr : IsRun separatingAutomaton () t)
    (hs : Spells (fun n => (t n).2.2 0) (fun n => oddZeros n 0)) :
    (t 0).2.2 0 = [true, false] := by
  obtain ⟨pos, hp0, hpos, hspell⟩ := hs
  have ht0 := hr.2.2 0
  simp only [separatingAutomaton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht0
  rcases ht0 with h | h | h
  · have hp1 : pos 1 = 1 := by simpa [h, hp0] using hpos 0
    have ht1 := hr.2.2 1
    simp only [separatingAutomaton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht1
    rcases ht1 with h' | h' | h'
    · have hx := hspell 1 0 (by simp [h'])
      simp [oddZeros, appendStream, h', hp1] at hx
    · have hx := hspell 1 0 (by simp [h'])
      simp [oddZeros, appendStream, h', hp1] at hx
    · have hx := hspell 1 1 (by simp [h'])
      simp [oddZeros, appendStream, h', hp1] at hx
  · simp [h]
  · have hx := hspell 0 0 (by simp [h])
    simp [oddZeros, appendStream, h, hp0] at hx

example (t : ℕ → Unit × Unit × (Fin 1 → List Bool))
    (hr : IsRun separatingAutomaton () t)
    (hs : Spells (fun n => (t n).2.2 0) (fun n => evenZeros n 0)) :
    (t 0).2.2 0 = [true] := by
  obtain ⟨pos, hp0, hpos, hspell⟩ := hs
  have ht0 := hr.2.2 0
  simp only [separatingAutomaton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht0
  rcases ht0 with h | h | h
  · simp [h]
  · have hp1 : pos 1 = 2 := by simpa [h, hp0] using hpos 0
    have ht1 := hr.2.2 1
    simp only [separatingAutomaton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht1
    rcases ht1 with h' | h' | h'
    · have hx := hspell 1 0 (by simp [h'])
      simp [evenZeros, appendStream, h', hp1] at hx
    · have hx := hspell 1 0 (by simp [h'])
      simp [evenZeros, appendStream, h', hp1] at hx
    · have hx := hspell 1 1 (by simp [h'])
      simp [evenZeros, appendStream, h', hp1] at hx
  · have hx := hspell 0 0 (by simp [h])
    simp [evenZeros, appendStream, h, hp0] at hx

example : IsAccepted separatingAutomaton () infiniteZeros :=
  universalPrefix_and_not_isUniversal_separatingAutomaton.1 _

example : ¬IsAccepted separatingAutomaton () (fun n _ => decide (n = 1)) :=
  universalPrefix_and_not_isUniversal_separatingAutomaton.2.1 _ rfl rfl

example : ¬IsUniversal separatingAutomaton () := by
  intro h
  exact universalPrefix_and_not_isUniversal_separatingAutomaton.2.1
    (fun n _ => decide (n = 1)) rfl rfl (h _)

example : ¬IsUniversal separatingAutomaton () :=
  universalPrefix_and_not_isUniversal_separatingAutomaton.2.2

end MathlibExtTest.TheoryOfComputation.MultiTapeInfiniteWords
