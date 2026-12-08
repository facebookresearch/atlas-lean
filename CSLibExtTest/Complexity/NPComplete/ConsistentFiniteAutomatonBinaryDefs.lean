/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinaryDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumInferredFiniteStateAutomaton

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (i : ConsistentFiniteAutomatonBinaryInstance) :
    consistentFiniteAutomatonBinaryDec (bitEncode i) = true ↔
      WellFormed (withBinaryAlphabet i) ∧ MinimumInferredFiniteStateAutomatonFeasible (withBinaryAlphabet i) := by
  simp [consistentFiniteAutomatonBinaryDec, bitDecode_bitEncode]

/-- Accept `0`, reject nothing, with one state. -/
private abbrev acceptZero : ConsistentFiniteAutomatonBinaryInstance := ([[0]], [], 1)

/-- Accept and reject `0`, with one state. -/
private abbrev both : ConsistentFiniteAutomatonBinaryInstance := ([[0]], [[0]], 1)

/-- The one-state automaton accepting every string. -/
private def acceptAll (σ : ℕ) : DFA (Fin 2) (Fin (σ + 1)) where
  step _ _ := 0
  start := 0
  accept := Set.univ

/-- No automaton accepts and rejects the same string `0`. -/
private theorem both_not_feasible :
    ¬ MinimumInferredFiniteStateAutomatonFeasible (withBinaryAlphabet both) := by
  rintro ⟨A, hacc, hrej⟩
  exact hrej [0] (by simp) (hacc [0] (by simp))

/-- The decision problem accepts `acceptZero`: the one-state automaton accepts everything. -/
example : consistentFiniteAutomatonBinaryDec (bitEncode acceptZero) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide,
    ⟨acceptAll 0, fun _ _ => Set.mem_univ _, fun w hw => by simp at hw⟩⟩

/-- It rejects `both`, a well-formed instance asking to accept and reject `0`. -/
example : WellFormed (withBinaryAlphabet both) ∧
    consistentFiniteAutomatonBinaryDec (bitEncode both) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [consistentFiniteAutomatonBinaryDec, bitDecode_bitEncode, both_not_feasible]⟩

/-- The binary letter bound belongs to well formedness: the string `2` names no letter of
`{0, 1}`, so the one-state automaton is consistent, and only well formedness rejects it. -/
example : MinimumInferredFiniteStateAutomatonFeasible
      (withBinaryAlphabet (([[2]], [], 1) : ConsistentFiniteAutomatonBinaryInstance)) ∧
    consistentFiniteAutomatonBinaryDec
      (bitEncode (([[2]], [], 1) : ConsistentFiniteAutomatonBinaryInstance)) = false := by
  have hw : ¬ WellFormed
      (withBinaryAlphabet (([[2]], [], 1) : ConsistentFiniteAutomatonBinaryInstance)) := by
    unfold WellFormed; decide
  exact ⟨⟨acceptAll 0, fun _ _ => Set.mem_univ _, fun w hw => by simp at hw⟩, by
    simp [consistentFiniteAutomatonBinaryDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: no state. -/
example : ¬ WellFormed
    (withBinaryAlphabet (([[0]], [], 0) : ConsistentFiniteAutomatonBinaryInstance)) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : consistentFiniteAutomatonBinaryDec [true] = false := by
  have h : bitDecode (α := ConsistentFiniteAutomatonBinaryInstance) [true] = none := rfl
  simp [consistentFiniteAutomatonBinaryDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary
