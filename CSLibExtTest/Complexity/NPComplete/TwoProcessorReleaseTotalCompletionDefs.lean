/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TotalCompletionTimeWithReleaseTimes (TotalCompletionTimeWithReleaseTimesInstance Task
  taskLength releaseTime)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TotalCompletionTimeWithReleaseTimesInstance) :
    twoProcessorReleaseTotalCompletionDec (bitEncode i) = true ↔
      TotalCompletionTimeWithReleaseTimes.WellFormed i ∧
        TwoProcessorReleaseTotalCompletionFeasible i := by
  simp [twoProcessorReleaseTotalCompletionDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := TotalCompletionTimeWithReleaseTimesInstance

/-- Two unit jobs released at `0`, bound `2`. -/
private abbrev yes : Inst := ([(1, 0), (1, 0)], 2)

/-- Three unit jobs released at `0`, bound `3`. -/
private abbrev no : Inst := ([(1, 0), (1, 0), (1, 0)], 3)

/-- Both jobs at time `0`, on different machines. -/
private theorem yes_feasible : TwoProcessorReleaseTotalCompletionFeasible yes :=
  ⟨fun _ => 0, fun t => t, by decide, by decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : twoProcessorReleaseTotalCompletionDec (bitEncode yes) = true := by
  have hw : TotalCompletionTimeWithReleaseTimes.WellFormed yes := by
    unfold TotalCompletionTimeWithReleaseTimes.WellFormed; decide
  simp [twoProcessorReleaseTotalCompletionDec, bitDecode_bitEncode, hw, yes_feasible]

/-- Bound `3` puts all three jobs at time `0`; two of them share a machine, and their intervals
`[0, 1)` overlap. -/
private theorem no_infeasible : ¬ TwoProcessorReleaseTotalCompletionFeasible no := by
  rintro ⟨σ, μ, hdis, -, hsum⟩
  have e : ∀ t, taskLength no t = 1 := by decide
  have hz : ∀ t, σ t = 0 := by
    change ∑ t : Fin 3, (σ t + taskLength no t) ≤ 3 at hsum
    simp only [Fin.sum_univ_three, e] at hsum
    intro t
    fin_cases t <;> simp <;> omega
  obtain ⟨t, t', hne, hμ⟩ := Fintype.exists_ne_map_eq_of_card_lt μ (by simp)
  have := hdis t t' hne hμ
  simp only [hz, e] at this
  omega

/-- It rejects the well-formed instance `no`. -/
example : TotalCompletionTimeWithReleaseTimes.WellFormed no ∧
    twoProcessorReleaseTotalCompletionDec (bitEncode no) = false := by
  refine ⟨by unfold TotalCompletionTimeWithReleaseTimes.WellFormed; decide, ?_⟩
  simp [twoProcessorReleaseTotalCompletionDec, bitDecode_bitEncode, no_infeasible]

/-- A job of length `0` is malformed, although it adds nothing to the total. -/
example : TwoProcessorReleaseTotalCompletionFeasible (([(0, 0)], 1) : Inst) ∧
    ¬ TotalCompletionTimeWithReleaseTimes.WellFormed (([(0, 0)], 1) : Inst) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, by decide, by decide, by decide⟩, ?_⟩
  unfold TotalCompletionTimeWithReleaseTimes.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorReleaseTotalCompletionDec [true] = false := by
  have h : bitDecode (α := TotalCompletionTimeWithReleaseTimesInstance) [true] = none := rfl
  simp [twoProcessorReleaseTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion
