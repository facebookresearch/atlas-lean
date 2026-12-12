/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.GuessingURASeparation

/-!
# Tests for register automata with guessing, unambiguity, and separation

Instantiations over equality atoms on `ℕ` for `GuessingURASeparation`:

* the pinned-guess lemma and the exact embedding of automata without guessing;
* `lastFreshLang`: one register with guessing, unambiguously, but no automaton without guessing;
* the two-query languages: disjoint, one register each without guessing (the second even
  unambiguous), no unambiguous separator without guessing, a one-register unambiguous separator
  with guessing;
* `existsLastRedLang`: one register without guessing, not deterministic, yet deterministically
  separable from every disjoint language of an automaton with guessing.

Concrete words are checked by `decide`, and `#print axioms` lists the axioms of the main results.
-/

@[expose] public section

namespace Cslib.Automata.Register.GuessingURASeparationTests

open Cslib.Automata.Register
open Cslib.Automata.Register.GuessingURASeparation

/-! ### Part 1 -/

/-- Along an accepting run trace of the unambiguous automaton for `lastFreshLang`, every stored
atom occurs in the input word. -/
theorem test_pinned_lastFresh {w : List (Unit × ℕ)} {cs : List (Config LFState ℕ 1)}
    (hcs : (lastFreshGURA (eqStructure ℕ) Unit).IsAcceptingRunTrace w cs)
    {c : Config LFState ℕ 1} (hc : c ∈ cs) {d : ℕ} (hd : d ∈ c.atoms) : d ∈ wordAtoms w :=
  GuessingRA.mem_wordAtoms_of_isUnambiguous lastFreshGURA_isUnambiguous hcs hc hd

/-- The embedding of the unambiguous automaton for `seqTwoQueryBlueAndLang` keeps its language and
its unambiguity. -/
theorem test_embedding :
    (blueAndURA (eqStructure ℕ)).toGuessingRA.language =
        (seqTwoQueryBlueAndLang : Language (SeqLabel × ℕ)) ∧
      (blueAndURA (eqStructure ℕ)).toGuessingRA.IsUnambiguous :=
  ⟨(RegisterAutomaton.language_toGuessingRA _).trans blueAndURA_language,
    RegisterAutomaton.isUnambiguous_toGuessingRA blueAndURA_isUnambiguous⟩

/-! ### Part 2 -/

theorem test_lastFresh :
    IsOneGURARecognizable (eqStructure ℕ) (lastFreshLang : Language (Unit × ℕ)) ∧
      ¬IsNRARecognizable (eqStructure ℕ) (lastFreshLang : Language (Unit × ℕ)) :=
  isOneRegGURA_and_not_isNRARecognizable_lastFreshLang

/-- `1 2 3` ends with a fresh atom, `1 2 1` does not. -/
theorem test_lastFresh_words :
    [((), (1 : ℕ)), ((), 2), ((), 3)] ∈ (lastFreshLang : Language (Unit × ℕ)) ∧
      [((), (1 : ℕ)), ((), 2), ((), 1)] ∉ (lastFreshLang : Language (Unit × ℕ)) := by
  refine ⟨⟨[((), 1), ((), 2)], ((), 3), rfl, by decide⟩, ?_⟩
  rintro ⟨t, q, h, hq⟩
  have h' : [((), (1 : ℕ)), ((), 2)] ++ [((), 1)] = t ++ [q] := h
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp h'
  exact hq (by decide)

/-! ### Part 3 -/

theorem test_seqTwoQuery :
    ∃ L₁ L₂ : Language (SeqLabel × ℕ),
      IsOneNRARecognizable (eqStructure ℕ) L₁ ∧ IsOneURARecognizable (eqStructure ℕ) L₂ ∧
      Disjoint L₁ L₂ ∧
      (¬∃ (r : ℕ) (Q : Type) (_ : Finite Q)
        (U : RegisterAutomaton (eqStructure ℕ) SeqLabel Q r),
        U.IsUnambiguous ∧ (∀ w ∈ L₁, w ∈ U.language) ∧ ∀ w ∈ L₂, w ∉ U.language) ∧
      ∃ L, IsOneGURARecognizable (eqStructure ℕ) L ∧ (∀ w ∈ L₁, w ∈ L) ∧ ∀ w ∈ L₂, w ∉ L :=
  exists_disjoint_oneReg_nra_not_ura_separable

/-- A word whose first query atom is last red, and a word with both query atoms last blue. -/
theorem test_seqTwoQuery_words :
    [(SeqLabel.red, (1 : ℕ)), (.blue, 2), (.q1, 1), (.blue, 3), (.q2, 3)] ∈
        (seqTwoQueryRedOrLang : Language (SeqLabel × ℕ)) ∧
      [(SeqLabel.blue, (1 : ℕ)), (.q1, 1), (.blue, 2), (.q2, 2)] ∈
        (seqTwoQueryBlueAndLang : Language (SeqLabel × ℕ)) := by
  refine ⟨⟨[(.red, 1), (.blue, 2)], 1, [(.blue, 3)], 3, rfl, ?_, ?_, Or.inl (by decide)⟩,
    ⟨[(.blue, 1)], 1, [(.blue, 2)], 2, rfl, ?_, ?_, by decide, by decide⟩⟩ <;>
    · unfold IsColorSeq
      decide

/-- No unambiguous automaton without guessing, with any number of registers, separates. -/
theorem test_no_ura_separator {Q : Type} {r : ℕ}
    (U : RegisterAutomaton (eqStructure ℕ) SeqLabel Q r) (hU : U.IsUnambiguous) :
    ¬((∀ w ∈ (seqTwoQueryRedOrLang : Language (SeqLabel × ℕ)), w ∈ U.language) ∧
      ∀ w ∈ (seqTwoQueryBlueAndLang : Language (SeqLabel × ℕ)), w ∉ U.language) :=
  fun ⟨hR, hB⟩ => not_exists_ura_separator_seqTwoQuery U hU hR hB

/-! ### Part 4 -/

theorem test_existsLastRed :
    IsOneNRARecognizable (eqStructure ℕ) (existsLastRedLang : Language (Color × ℕ)) ∧
      ¬IsDRARecognizable (eqStructure ℕ) (existsLastRedLang : Language (Color × ℕ)) :=
  ⟨isOneRegNRA_existsLastRedLang, not_isDRARecognizable_existsLastRedLang⟩

/-- In `red 1, red 2, blue 1` the atom `2` is live and `1` is not. -/
theorem test_liveRed_word :
    (2 : ℕ) ∈ liveRedAtoms [(Color.red, (1 : ℕ)), (.red, 2), (.blue, 1)] ∧
      (1 : ℕ) ∉ liveRedAtoms [(Color.red, (1 : ℕ)), (.red, 2), (.blue, 1)] := by
  rw [mem_liveRedAtoms_iff, mem_liveRedAtoms_iff]
  decide

/-- Against any automaton with guessing and three registers whose language avoids
`existsLastRedLang`, a deterministic and an unambiguous separator exist. -/
theorem test_existsLastRed_separators {Q : Type} (B : GuessingRA (eqStructure ℕ) Color Q 3)
    (hB : Disjoint (existsLastRedLang : Language (Color × ℕ)) B.language) :
    (∃ L : Language (Color × ℕ), IsDRARecognizable (eqStructure ℕ) L ∧
      (∀ w ∈ (existsLastRedLang : Language (Color × ℕ)), w ∈ L) ∧ Disjoint L B.language) ∧
    ∃ L : Language (Color × ℕ), IsGURARecognizable (eqStructure ℕ) L ∧
      (∀ w ∈ (existsLastRedLang : Language (Color × ℕ)), w ∈ L) ∧ Disjoint L B.language :=
  ⟨exists_dra_separator_existsLastRed_of_disjoint_gra B hB,
    exists_gura_separator_existsLastRed_of_disjoint_gra B hB⟩

/-- The bounded live-red automaton with capacity two is deterministic. -/
theorem test_liveRedBoundDRA_det :
    (liveRedBoundDRA (eqStructure ℕ) 2).IsDeterministic :=
  liveRedBoundDRA_isDeterministic 2

end Cslib.Automata.Register.GuessingURASeparationTests

/-! ### Axioms of the main results -/

#print axioms Cslib.Automata.Register.GuessingRA.isAcceptingRunTrace_smul
#print axioms Cslib.Automata.Register.GuessingRA.mem_wordAtoms_of_isUnambiguous
#print axioms Cslib.Automata.Register.RegisterAutomaton.language_toGuessingRA
#print axioms Cslib.Automata.Register.RegisterAutomaton.isUnambiguous_toGuessingRA
#print axioms Cslib.Automata.Register.RegisterAutomaton.isUnambiguous_of_isDeterministic
#print axioms Cslib.Automata.Register.GuessingURASeparation.isOneRegGURA_lastFreshLang
#print axioms Cslib.Automata.Register.GuessingURASeparation.not_isNRARecognizable_lastFreshLang
#print axioms Cslib.Automata.Register.GuessingURASeparation.disjoint_seqTwoQuery
#print axioms Cslib.Automata.Register.GuessingURASeparation.isOneRegNRA_seqTwoQueryRedOrLang
#print axioms Cslib.Automata.Register.GuessingURASeparation.isOneRegURA_seqTwoQueryBlueAndLang
#print axioms Cslib.Automata.Register.GuessingURASeparation.not_exists_ura_separator_seqTwoQuery
#print axioms Cslib.Automata.Register.GuessingURASeparation.exists_oneReg_gura_separator_seqTwoQuery
#print axioms
  Cslib.Automata.Register.GuessingURASeparation.exists_disjoint_oneReg_nra_not_ura_separable
#print axioms Cslib.Automata.Register.GuessingURASeparation.mem_liveRedAtoms_iff
#print axioms Cslib.Automata.Register.GuessingURASeparation.isOneRegNRA_existsLastRedLang
#print axioms Cslib.Automata.Register.GuessingURASeparation.not_isDRARecognizable_existsLastRedLang
#print axioms Cslib.Automata.Register.GuessingURASeparation.card_liveRedAtoms_le_of_disjoint_gra
#print axioms Cslib.Automata.Register.GuessingURASeparation.liveRedBoundDRA_isDeterministic
#print axioms Cslib.Automata.Register.GuessingURASeparation.liveRedBoundDRA_language
#print axioms
  Cslib.Automata.Register.GuessingURASeparation.exists_dra_separator_existsLastRed_of_disjoint_gra
#print axioms
  Cslib.Automata.Register.GuessingURASeparation.exists_gura_separator_existsLastRed_of_disjoint_gra
#print axioms Cslib.Automata.Register.GuessingURASeparationTests.test_seqTwoQuery_words
#print axioms Cslib.Automata.Register.GuessingURASeparationTests.test_liveRed_word
