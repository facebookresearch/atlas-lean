/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ReductionOfIncompletelySpecifiedAutomataDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ReductionOfIncompletelySpecifiedAutomata

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ReductionOfIncompletelySpecifiedAutomataInstance) :
    reductionOfIncompletelySpecifiedAutomataDec (bitEncode i) = true ↔
      WellFormed i ∧ ReductionOfIncompletelySpecifiedAutomataFeasible i := by
  simp [reductionOfIncompletelySpecifiedAutomataDec, bitDecode_bitEncode]

/-- The two-state unary automaton that flips state on every letter, starting in the accepting
state `0`: it accepts exactly the words of even length. -/
private abbrev flipTrans : List ((ℕ × ℕ) × ℕ) := [((0, 0), 1), ((1, 0), 0)]

/-- The flip transition function on two states and one letter. -/
private abbrev flip : Fin 2 → Fin 1 → Fin 2 := fun q _ => if q = 0 then 1 else 0

/-- A one-state automaton accepts the empty word exactly when it accepts the word `0`. -/
private theorem one_state {k : ℕ} (hk : k ≤ 1) (B : DFA (Fin 1) (Fin k)) :
    ([] ∈ B.accepts ↔ [0] ∈ B.accepts) := by
  have hs : Subsingleton (Fin k) := ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval_nil, DFA.eval_singleton,
    Subsingleton.elim (B.step B.start 0) B.start]

/-- The flip automaton with bound `K`: fully specified, start `0`, accepting `0`. -/
private abbrev evenLen (K : ℕ) : ReductionOfIncompletelySpecifiedAutomataInstance :=
  (2, 1, flipTrans, 0, [0], K)

/-- `flip` extends the specified transitions of the flip automaton. -/
private theorem flip_extends (K : ℕ) : Extends (evenLen K) flip := by
  intro q a q' h
  fin_cases q <;> fin_cases a <;> simp_all
  decide

/-- The flip automaton itself has two states, so bound `2` holds. -/
example : reductionOfIncompletelySpecifiedAutomataDec (bitEncode (evenLen 2)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, by decide, flip, flip_extends 2, 2, le_rfl,
    completion (evenLen 2) flip 0, rfl⟩

/-- Even length needs two states: a one-state automaton accepts the empty word exactly when it
accepts `0`, while the flip automaton accepts the first and rejects the second. -/
private theorem evenLen_one_infeasible : ¬ ReductionOfIncompletelySpecifiedAutomataFeasible
    (evenLen 1) := by
  rintro ⟨hq, d, hext, k, hk, B, hB⟩
  have hd : (d 0 0 : ℕ) = 1 := hext 0 0 1 (by simp)
  have h := one_state hk B
  rw [hB, DFA.mem_accepts, DFA.mem_accepts, DFA.eval_nil, DFA.eval_singleton] at h
  simp only [completion, Set.mem_ofPred_eq] at h
  simp [hd] at h

/-- The decision problem rejects `evenLen 1`, a well-formed instance. -/
example : WellFormed (evenLen 1) ∧
    reductionOfIncompletelySpecifiedAutomataDec (bitEncode (evenLen 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases hd : reductionOfIncompletelySpecifiedAutomataDec (bitEncode (evenLen 1))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 evenLen_one_infeasible

/-- Unspecified transitions are free: with no transition listed, sending every letter to the
accepting start state gives an automaton accepting every word, which one state also accepts. -/
example : ReductionOfIncompletelySpecifiedAutomataFeasible
    ((2, 1, [], 0, [0], 1) : ReductionOfIncompletelySpecifiedAutomataInstance) := by
  refine ⟨by decide, fun _ _ => 0, fun _ _ _ h => by simp at h, 1, le_rfl,
    ⟨fun _ _ => 0, 0, Set.univ⟩, ?_⟩
  ext x
  simp only [DFA.mem_accepts, Set.mem_univ, true_iff, completion, Set.mem_ofPred_eq]
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a _ => simp [DFA.eval_append_singleton]

/-- Malformed: an accept state `5` outside the one state. The completed automaton accepts
nothing, and so does a one-state automaton, so the feasibility predicate alone accepts the
instance; `WellFormed` rejects it. -/
example : ReductionOfIncompletelySpecifiedAutomataFeasible
      ((1, 1, [], 0, [5], 1) : ReductionOfIncompletelySpecifiedAutomataInstance) ∧
    ¬ WellFormed ((1, 1, [], 0, [5], 1) : ReductionOfIncompletelySpecifiedAutomataInstance) := by
  refine ⟨⟨by decide, fun _ _ => 0, fun _ _ _ h => by simp at h, 1, le_rfl,
    ⟨fun _ _ => 0, 0, ∅⟩, ?_⟩, by unfold WellFormed; decide⟩
  ext x
  simp only [DFA.mem_accepts, Set.mem_empty_iff_false, false_iff, completion, Set.mem_ofPred_eq]
  have hs : ∀ s : Fin 1, (s : ℕ) ∉ [5] := by decide
  exact hs _

/-- Malformed: two different targets for state `0` and letter `0`, and the bound `0`. -/
example : ¬ WellFormed ((2, 1, [((0, 0), 0), ((0, 0), 1)], 0, [0], 1) :
      ReductionOfIncompletelySpecifiedAutomataInstance) ∧
    ¬ WellFormed (evenLen 0) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : reductionOfIncompletelySpecifiedAutomataDec [true] = false := by
  have h : bitDecode (α := ReductionOfIncompletelySpecifiedAutomataInstance) [true] = none := rfl
  simp [reductionOfIncompletelySpecifiedAutomataDec, h]

end MetaMathlibExt.Complexity.NPComplete.ReductionOfIncompletelySpecifiedAutomata
