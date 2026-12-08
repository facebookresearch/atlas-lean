/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ReductionOfIncompletelySpecifiedAutomataFixedKDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ReductionOfIncompletelySpecifiedAutomataFixedK

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ReductionOfIncompletelySpecifiedAutomata

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (K : ℕ) (i : FixedBoundInstance) :
    fixedBoundDec K (bitEncode i) = true ↔
      WellFormed (withBound i K) ∧
        ReductionOfIncompletelySpecifiedAutomataFeasible (withBound i K) := by
  simp [fixedBoundDec, bitDecode_bitEncode]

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

/-- The flip automaton: fully specified, start `0`, accepting `0`. -/
private abbrev evenLen : FixedBoundInstance := (2, 1, flipTrans, 0, [0])

/-- `flip` extends the specified transitions of the flip automaton. -/
private theorem flip_extends (K : ℕ) : Extends (withBound evenLen K) flip := by
  intro q a q' h
  fin_cases q <;> fin_cases a <;> simp_all
  decide

/-- With the bound fixed to `2`, the flip automaton itself qualifies. -/
example : fixedBoundDec 2 (bitEncode evenLen) = true :=
  (dec_bitEncode 2 _).2 ⟨by unfold WellFormed; decide, by decide, flip, flip_extends 2, 2, le_rfl,
    completion (withBound evenLen 2) flip 0, rfl⟩

/-- With the bound fixed to `1` the same automaton is rejected: a one-state automaton accepts
the empty word exactly when it accepts `0`, while the flip automaton accepts only the first. -/
example : WellFormed (withBound evenLen 1) ∧ fixedBoundDec 1 (bitEncode evenLen) = false := by
  have hf : ¬ ReductionOfIncompletelySpecifiedAutomataFeasible (withBound evenLen 1) := by
    rintro ⟨hq, d, hext, k, hk, B, hB⟩
    have hd : (d 0 0 : ℕ) = 1 := hext 0 0 1 (by simp)
    have h := one_state hk B
    rw [hB, DFA.mem_accepts, DFA.mem_accepts, DFA.eval_nil, DFA.eval_singleton] at h
    simp only [completion, Set.mem_ofPred_eq] at h
    simp [hd] at h
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases hd : fixedBoundDec 1 (bitEncode evenLen)
  · rfl
  · exact absurd ((dec_bitEncode 1 _).1 hd).2 hf

/-- The bound `0` makes every instance malformed. -/
example (i : FixedBoundInstance) : fixedBoundDec 0 (bitEncode i) = false := by
  cases hd : fixedBoundDec 0 (bitEncode i)
  · rfl
  · exact absurd ((dec_bitEncode 0 _).1 hd).1.2.2.2.2 (lt_irrefl 0)

/-- Malformed: an accept state `5` outside the one state. The completed automaton accepts
nothing, and so does a one-state automaton, so the feasibility predicate alone accepts the
instance; `WellFormed` rejects it. -/
example : ReductionOfIncompletelySpecifiedAutomataFeasible
      (withBound ((1, 1, [], 0, [5]) : FixedBoundInstance) 1) ∧
    fixedBoundDec 1 (bitEncode ((1, 1, [], 0, [5]) : FixedBoundInstance)) = false := by
  have hf : ReductionOfIncompletelySpecifiedAutomataFeasible
      (withBound ((1, 1, [], 0, [5]) : FixedBoundInstance) 1) := by
    refine ⟨by decide, fun _ _ => 0, fun _ _ _ h => by simp at h, 1, le_rfl,
      ⟨fun _ _ => 0, 0, ∅⟩, ?_⟩
    ext x
    simp only [DFA.mem_accepts, Set.mem_empty_iff_false, false_iff, completion,
      Set.mem_ofPred_eq]
    have hs : ∀ s : Fin 1, (s : ℕ) ∉ [5] := by decide
    exact hs _
  refine ⟨hf, ?_⟩
  cases hd : fixedBoundDec 1 (bitEncode ((1, 1, [], 0, [5]) : FixedBoundInstance))
  · rfl
  · exact absurd ((dec_bitEncode 1 _).1 hd).1 (by unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example (K : ℕ) : fixedBoundDec K [true] = false := by
  have h : bitDecode (α := FixedBoundInstance) [true] = none := rfl
  simp [fixedBoundDec, h]

end MetaMathlibExt.Complexity.NPComplete.ReductionOfIncompletelySpecifiedAutomataFixedK
