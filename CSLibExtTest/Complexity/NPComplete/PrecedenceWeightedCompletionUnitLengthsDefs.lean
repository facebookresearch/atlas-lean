/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengthsDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths

open MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecedenceWeightedCompletionInstance) :
    precedenceWeightedCompletionUnitLengthsDec (bitEncode i) = true ↔
      RestrictedWellFormed i ∧ PrecedenceWeightedCompletionFeasible i := by
  simp [precedenceWeightedCompletionUnitLengthsDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := PrecedenceWeightedCompletionInstance

/-- The only orderings of two jobs. -/
private theorem perm_two (order : List ℕ) (h : order.Perm (List.range 2)) :
    order = [0, 1] ∨ order = [1, 0] := by
  have hl := h.length_eq
  simp only [List.length_range] at hl
  match order, hl with
  | [a, b], _ =>
    have ha : a ∈ List.range 2 := h.subset (by simp)
    have hb : b ∈ List.range 2 := h.subset (by simp)
    simp only [List.mem_range] at ha hb
    interval_cases a <;> interval_cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by decide)

/-- Two unit jobs of weight `1`, job `0` before job `1`, bound `3`. -/
private abbrev yes : Inst := ([(1, 1), (1, 1)], [(0, 1)], 3)

/-- Unit jobs of weights `1` and `5`, job `0` before job `1`, bound `10`: the forced order costs
`1 + 5 · 2 = 11`, the reverse would cost `5 + 2 = 7`. -/
private abbrev no : Inst := ([(1, 1), (1, 5)], [(0, 1)], 10)

/-- The order `0, 1` meets the precedence and the bound. -/
private theorem yes_feasible : PrecedenceWeightedCompletionFeasible yes :=
  ⟨[0, 1], by decide, by decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : precedenceWeightedCompletionUnitLengthsDec (bitEncode yes) = true := by
  have hw : RestrictedWellFormed yes := by unfold RestrictedWellFormed WellFormed; decide
  simp [precedenceWeightedCompletionUnitLengthsDec, bitDecode_bitEncode, hw, yes_feasible]

/-- Only the order `0, 1` meets the precedence, and it costs `11 > 10`. -/
private theorem no_infeasible : ¬ PrecedenceWeightedCompletionFeasible no := by
  rintro ⟨order, hp, hprec, hK⟩
  rcases perm_two order hp with rfl | rfl
  · revert hK; decide
  · exact absurd (hprec (0, 1) (by simp)) (by decide)

/-- It rejects the well-formed instance `no`. -/
example : RestrictedWellFormed no ∧
    precedenceWeightedCompletionUnitLengthsDec (bitEncode no) = false := by
  refine ⟨by unfold RestrictedWellFormed WellFormed; decide, ?_⟩
  simp [precedenceWeightedCompletionUnitLengthsDec, bitDecode_bitEncode, no_infeasible]

/-- A job of length `2` meets the parent's conditions and the bound, but the restriction asks for
unit lengths. -/
example : WellFormed (([(2, 1)], [], 2) : Inst) ∧
    PrecedenceWeightedCompletionFeasible (([(2, 1)], [], 2) : Inst) ∧
    ¬ RestrictedWellFormed (([(2, 1)], [], 2) : Inst) := by
  refine ⟨by unfold WellFormed; decide, ⟨[0], by decide, by decide, by decide⟩, ?_⟩
  unfold RestrictedWellFormed WellFormed; decide

/-- A unit job of weight `0`, or the bound `0`, is malformed, although each instance is
feasible. -/
example : PrecedenceWeightedCompletionFeasible (([(1, 0)], [], 1) : Inst) ∧
    ¬ RestrictedWellFormed (([(1, 0)], [], 1) : Inst) ∧
    PrecedenceWeightedCompletionFeasible (([], [], 0) : Inst) ∧
    ¬ RestrictedWellFormed (([], [], 0) : Inst) := by
  refine ⟨⟨[0], by decide, by decide, by decide⟩, ?_, ⟨[], by decide, by decide, by decide⟩, ?_⟩ <;>
    (unfold RestrictedWellFormed WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceWeightedCompletionUnitLengthsDec [true] = false := by
  have h : bitDecode (α := PrecedenceWeightedCompletionInstance) [true] = none := rfl
  simp [precedenceWeightedCompletionUnitLengthsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths
