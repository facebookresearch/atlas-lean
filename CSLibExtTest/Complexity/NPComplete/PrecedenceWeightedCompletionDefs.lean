/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecedenceWeightedCompletionInstance) :
    precedenceWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceWeightedCompletionFeasible i := by
  simp [precedenceWeightedCompletionDec, bitDecode_bitEncode]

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

/-- Two jobs `(1, 1)`, job `0` before job `1`, bound `3`. -/
private abbrev yes : Inst := ([(1, 1), (1, 1)], [(0, 1)], 3)

/-- Jobs `(1, 1)` and `(2, 5)` with job `0` before job `1`, bound `13`: the forced order costs
`1 + 5 · 3 = 16`, the reverse would cost `5 · 2 + 1 · 3 = 13`. -/
private abbrev no : Inst := ([(1, 1), (2, 5)], [(0, 1)], 13)

/-- Order `0, 1` completes at `1` and `2`: weighted total `3`. -/
example : WeightedCompletion yes.1 [0, 1] = 3 := by decide

/-- An index outside the job list reads as the job `(0, 0)` and adds nothing. -/
example : WeightedCompletion yes.1 [7] = 0 ∧ WeightedCompletionStep yes.1 (4, 9) 7 = (4, 9) := by
  decide

/-- The order `0, 1` meets the precedence and the bound. -/
private theorem yes_feasible : PrecedenceWeightedCompletionFeasible yes :=
  ⟨[0, 1], by decide, by decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : precedenceWeightedCompletionDec (bitEncode yes) = true := by
  have hw : WellFormed yes := by unfold WellFormed; decide
  simp [precedenceWeightedCompletionDec, bitDecode_bitEncode, hw, yes_feasible]

/-- Only the order `0, 1` meets the precedence, and it costs `16 > 13`. -/
private theorem no_infeasible : ¬ PrecedenceWeightedCompletionFeasible no := by
  rintro ⟨order, hp, hprec, hK⟩
  rcases perm_two order hp with rfl | rfl
  · revert hK; decide
  · exact absurd (hprec (0, 1) (by simp)) (by decide)

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ precedenceWeightedCompletionDec (bitEncode no) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [precedenceWeightedCompletionDec, bitDecode_bitEncode, no_infeasible]

/-- A precedence pair naming the missing job `5`: `List.idxOf` puts the absent index last, so the
order `0, 1` satisfies it and the instance is feasible, but it is malformed. -/
example : PrecedenceWeightedCompletionFeasible (([(1, 1), (1, 1)], [(0, 5)], 3) : Inst) ∧
    ¬ WellFormed (([(1, 1), (1, 1)], [(0, 5)], 3) : Inst) := by
  refine ⟨⟨[0, 1], by decide, by decide, by decide⟩, ?_⟩
  unfold WellFormed; decide

/-- A precedence pair of a job with itself is malformed. -/
example : ¬ WellFormed (([(1, 1)], [(0, 0)], 3) : Inst) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := PrecedenceWeightedCompletionInstance) [true] = none := rfl
  simp [precedenceWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion
