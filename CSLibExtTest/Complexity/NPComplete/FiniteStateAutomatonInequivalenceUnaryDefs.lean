/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceUnaryDefs

namespace MetaMathlibExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceUnary

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : AutomatonInequivalenceInstance) :
    automatonInequivalenceUnaryDec (bitEncode i) = true ↔ WellFormed i ∧ AutomatonInequivalenceFeasible i := by
  simp [automatonInequivalenceUnaryDec, bitDecode_bitEncode]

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

/-- The decision problem accepts `epsOnly` against `none1` over one letter. -/
example : automatonInequivalenceUnaryDec
    (bitEncode ((1, epsOnly, none1) : AutomatonInequivalenceInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed AutomatonWellFormed; decide, eps_ne_none⟩

/-- It rejects an automaton against itself, a well-formed instance with equal languages. -/
example : WellFormed ((1, epsOnly, epsOnly) : AutomatonInequivalenceInstance) ∧
    automatonInequivalenceUnaryDec
      (bitEncode ((1, epsOnly, epsOnly) : AutomatonInequivalenceInstance)) = false := by
  have hinf : ¬ AutomatonInequivalenceFeasible ((1, epsOnly, epsOnly) :
      AutomatonInequivalenceInstance) := fun h => h rfl
  exact ⟨by unfold WellFormed AutomatonWellFormed; decide, by
    simp [automatonInequivalenceUnaryDec, bitDecode_bitEncode, hinf]⟩

/-- The alphabet size is not consulted by feasibility: with `m = 2` the languages still differ,
and only the one-letter requirement rejects the instance. -/
example : AutomatonInequivalenceFeasible ((2, epsOnly, none1) : AutomatonInequivalenceInstance) ∧
    automatonInequivalenceUnaryDec
      (bitEncode ((2, epsOnly, none1) : AutomatonInequivalenceInstance)) = false := by
  have hw : ¬ WellFormed ((2, epsOnly, none1) : AutomatonInequivalenceInstance) := by
    unfold WellFormed AutomatonWellFormed; decide
  exact ⟨eps_ne_none, by simp [automatonInequivalenceUnaryDec, bitDecode_bitEncode, hw]⟩

/-- Every nonempty word is rejected by an automaton without transitions. -/
example (a : ℕ) (w : List ℕ) : a :: w ∉ (toEncodedNFA epsOnly).language := fun h =>
  absurd (Cslib.Automata.EncodedNFA.acceptsB_iff.2 h) (by rw [nonempty_rejected]; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : automatonInequivalenceUnaryDec [true] = false := by
  have h : bitDecode (α := AutomatonInequivalenceInstance) [true] = none := rfl
  simp [automatonInequivalenceUnaryDec, h]

end MetaMathlibExt.Complexity.NPComplete.FiniteStateAutomatonInequivalenceUnary
