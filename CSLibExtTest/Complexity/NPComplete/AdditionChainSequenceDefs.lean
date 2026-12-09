/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AdditionChainSequenceDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : AdditionChainSequenceInstance) :
    additionChainSequenceDec (bitEncode i) = true ↔
      WellFormed i ∧ AdditionChainSequenceFeasible i := by
  simp [additionChainSequenceDec, bitDecode_bitEncode]

/-- An element may double an earlier one: `1, 2, 4` is an addition chain. -/
example : IsAdditionChain [1, 2, 4] := by unfold IsAdditionChain; decide

/-- A chain must start at `1` and increase strictly. -/
example : ¬ IsAdditionChain [2, 4] ∧ ¬ IsAdditionChain [1, 2, 2] := by
  unfold IsAdditionChain; decide

/-- The chain `1, 2, 3` of three terms contains the targets `2` and `3`. -/
private theorem two_three_feasible : AdditionChainSequenceFeasible ([2, 3], 2) :=
  ⟨[1, 2, 3], by unfold IsAdditionChain; decide, le_rfl, by decide⟩

/-- The decision problem accepts the targets `2, 3` with bound `2`. -/
example : additionChainSequenceDec (bitEncode (([2, 3], 2) : AdditionChainSequenceInstance)) =
    true := by
  have hw : WellFormed (([2, 3], 2) : AdditionChainSequenceInstance) := by
    unfold WellFormed; decide
  simp [additionChainSequenceDec, bitDecode_bitEncode, hw, two_three_feasible]

/-- A chain of at most two terms is `1` or `1, 2`, so it misses the target `4`. -/
private theorem four_infeasible :
    ¬ AdditionChainSequenceFeasible (([4], 1) : AdditionChainSequenceInstance) := by
  rintro ⟨a, ⟨hh, -, hsum⟩, hlen, hmem⟩
  have h4 := hmem 4 (by simp)
  change a.length ≤ 2 at hlen
  match a, hh, hsum, hlen, h4 with
  | [b], hh, _, _, h4 => simp at hh h4; omega
  | [b, x], hh, hsum, _, h4 =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    obtain ⟨j, k, hj, hk, he⟩ := hsum ⟨1, by simp⟩ (by simp)
    fin_cases j <;> fin_cases k <;> simp_all

/-- The decision problem rejects the well-formed target `4` with bound `1`. -/
example : WellFormed (([4], 1) : AdditionChainSequenceInstance) ∧
    additionChainSequenceDec (bitEncode (([4], 1) : AdditionChainSequenceInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [additionChainSequenceDec, bitDecode_bitEncode, four_infeasible]

/-- With bound `0` the one-term chain `1` covers the target `1`. -/
private theorem bound_zero_feasible :
    AdditionChainSequenceFeasible (([1], 0) : AdditionChainSequenceInstance) :=
  ⟨[1], by unfold IsAdditionChain; decide, le_rfl, by decide⟩

/-- Well-formedness requires a positive bound, so the decision problem rejects bound `0`. -/
example : ¬ WellFormed (([1], 0) : AdditionChainSequenceInstance) ∧
    additionChainSequenceDec (bitEncode (([1], 0) : AdditionChainSequenceInstance)) = false := by
  have hw : ¬ WellFormed (([1], 0) : AdditionChainSequenceInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [additionChainSequenceDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: no targets, and the target `0`. -/
example : ¬ WellFormed (([], 1) : AdditionChainSequenceInstance) ∧
    ¬ WellFormed (([0], 1) : AdditionChainSequenceInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : additionChainSequenceDec [true] = false := by
  have h : bitDecode (α := AdditionChainSequenceInstance) [true] = none := rfl
  simp [additionChainSequenceDec, h]

end MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence
