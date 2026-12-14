/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.DA.SeparatingWords

/-! # Tests for separating words by finite automata -/

open Cslib.SeparatingWordsWanted Cslib.SeparatingWords

/-- The automaton over `Fin 2` whose state is the last letter read, accepting the letter `a`. -/
def lastLetter (a : Fin 2) : DFA (Fin 2) (Fin 2) := ⟨fun _ b => b, a, {a}⟩

/-- An automaton with at most one state accepts both one-letter words `[0]` and `[1]` or
neither. -/
theorem not_separates_of_card_le_one {Q : Type} [Fintype Q] (hQ : Fintype.card Q ≤ 1)
    (M : DFA (Fin 2) Q) (h0 : [0] ∈ M.accepts) : [1] ∈ M.accepts := by
  have := Fintype.card_le_one_iff_subsingleton.mp hQ
  rw [DFA.mem_accepts] at h0 ⊢
  rwa [Subsingleton.elim (M.eval [1]) (M.eval [0])]

-- Two one-letter words need two states, and the last-letter automaton separates them.
example : (sep.{0, 0} [(0 : Fin 2)] [1] (by decide)).1 = 2 := by
  generalize sep.{0, 0} [(0 : Fin 2)] [1] (by decide) = s
  obtain ⟨n, ⟨M, hw, hx⟩, hmin⟩ := s
  show n = 2
  refine le_antisymm ?_ ?_
  · simpa using hmin (Fin 2) (lastLetter 0) (by simp [lastLetter, DFA.mem_accepts])
      (by simp [lastLetter, DFA.mem_accepts])
  · by_contra! hn
    exact hx (not_separates_of_card_le_one (by simpa using Nat.lt_succ_iff.mp hn) M hw)

-- For words of length one, the worst case is two states.
example : (worstCaseSep 1 le_rfl).1 = 2 := by
  generalize worstCaseSep 1 le_rfl = s
  obtain ⟨m, -, -, -, hleast⟩ := s
  show m = 2
  refine hleast.unique ⟨fun w x hwx hw hx => ?_, fun k hk => ?_⟩
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hw
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hx
    have hab : b ≠ a := by
      rintro rfl
      exact hwx rfl
    exact ⟨Fin 2, inferInstance, lastLetter a, by simp,
      by simp [lastLetter, DFA.mem_accepts], by simp [lastLetter, DFA.mem_accepts, hab]⟩
  · obtain ⟨Q, _, M, hcard, hw, hx⟩ := hk [0] [1] (by decide) rfl rfl
    by_contra! hk2
    exact hx (not_separates_of_card_le_one (by omega) M hw)

-- The worst case is attained by a pair of distinct words and bounds `sep` of every pair.
example (n : ℕ) (hn : 1 ≤ n) (w x : List (Fin 2)) (hwx : w ≠ x) (hw : w.length = n)
    (hx : x.length = n) : (sep.{0, 0} w x hwx).1 ≤ (worstCaseSep n hn).1 :=
  (worstCaseSep n hn).2.2.2.1.2 ⟨w, x, hwx, hw, hx, rfl⟩
