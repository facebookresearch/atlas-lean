/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceFiniteDefs

namespace MetaMathlibExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceFinite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceUnary

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : AutomatonInequivalenceInstance) :
    automatonInequivalenceFiniteDec (bitEncode i) = true ↔ WellFormed i ∧ AutomatonInequivalenceFeasible i := by
  simp [automatonInequivalenceFiniteDec, bitDecode_bitEncode]

/-- One state, initial and accepting, and no transition: it accepts only the empty word. -/
private abbrev epsOnly : AutomatonData := (1, 0, [0], [])

/-- One state, not accepting, and no transition: it accepts nothing. -/
private abbrev none1 : AutomatonData := (1, 0, [], [])

/-- Without transitions an automaton rejects every nonempty word: the first letter leads
nowhere. -/
private theorem nonempty_rejected (n s : ℕ) (acc : List ℕ) (a : ℕ) (w : List ℕ) :
    (toEncodedNFA (n, s, acc, [])).acceptsB (a :: w) = false := by
  have hnil : ∀ v : List ℕ, List.foldl (toEncodedNFA (n, s, acc, [])).stepList [] v = [] := by
    intro v
    induction v with
    | nil => rfl
    | cons b v ih => exact ih
  simp only [Cslib.Automata.EncodedNFA.acceptsB, Cslib.Automata.EncodedNFA.run, List.foldl_cons]
  rw [show (toEncodedNFA (n, s, acc, [])).stepList _ a = [] from rfl, hnil]
  rfl

/-- `epsOnly` and `none1` differ on the empty word. -/
private theorem eps_ne_none : (toEncodedNFA epsOnly).language ≠ (toEncodedNFA none1).language := by
  intro h
  have h1 : [] ∈ (toEncodedNFA epsOnly).language :=
    Cslib.Automata.EncodedNFA.acceptsB_iff.1 (by decide)
  rw [h] at h1
  exact absurd (Cslib.Automata.EncodedNFA.acceptsB_iff.2 h1) (by decide)

/-- An automaton without transitions has a finite language: at most the empty word. -/
private theorem finite_of_no_trans (n s : ℕ) (acc : List ℕ) :
    Set.Finite (toEncodedNFA (n, s, acc, [])).language := by
  refine (Set.finite_singleton ([] : List ℕ)).subset fun w hw => ?_
  cases w with
  | nil => rfl
  | cons a w =>
    exact absurd (Cslib.Automata.EncodedNFA.acceptsB_iff.2 hw) (by rw [nonempty_rejected]; decide)

/-- The decision problem accepts `epsOnly` against `none1`, both with finite languages. -/
example : automatonInequivalenceFiniteDec
    (bitEncode ((1, epsOnly, none1) : AutomatonInequivalenceInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold AutomatonWellFormed; decide,
    by unfold AutomatonWellFormed; decide, finite_of_no_trans _ _ _, finite_of_no_trans _ _ _⟩,
    eps_ne_none⟩

/-- It rejects an automaton against itself, a well-formed instance with equal languages. -/
example : WellFormed ((1, epsOnly, epsOnly) : AutomatonInequivalenceInstance) ∧
    automatonInequivalenceFiniteDec
      (bitEncode ((1, epsOnly, epsOnly) : AutomatonInequivalenceInstance)) = false := by
  have hinf : ¬ AutomatonInequivalenceFeasible ((1, epsOnly, epsOnly) :
      AutomatonInequivalenceInstance) := fun h => h rfl
  exact ⟨⟨by unfold AutomatonWellFormed; decide, by unfold AutomatonWellFormed; decide,
    finite_of_no_trans _ _ _, finite_of_no_trans _ _ _⟩, by
    simp [automatonInequivalenceFiniteDec, bitDecode_bitEncode, hinf]⟩

/-- It rejects an automaton whose initial state `5` is out of range: it accepts the empty word,
so the languages still differ, and only well formedness rejects it. -/
example : AutomatonInequivalenceFeasible
      ((1, (1, 5, [5], []), none1) : AutomatonInequivalenceInstance) ∧
    automatonInequivalenceFiniteDec
      (bitEncode ((1, (1, 5, [5], []), none1) : AutomatonInequivalenceInstance)) = false := by
  have hw : ¬ WellFormed ((1, (1, 5, [5], []), none1) : AutomatonInequivalenceInstance) :=
    fun h => absurd h.1.1 (by decide)
  refine ⟨fun h => ?_, by simp [automatonInequivalenceFiniteDec, bitDecode_bitEncode, hw]⟩
  have h1 : [] ∈ (toEncodedNFA (1, 5, [5], [])).language :=
    Cslib.Automata.EncodedNFA.acceptsB_iff.1 (by decide)
  rw [h] at h1
  exact absurd (Cslib.Automata.EncodedNFA.acceptsB_iff.2 h1) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : automatonInequivalenceFiniteDec [true] = false := by
  have h : bitDecode (α := AutomatonInequivalenceInstance) [true] = none := rfl
  simp [automatonInequivalenceFiniteDec, h]

end MetaMathlibExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceFinite
