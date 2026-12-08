/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimaxApprovalVotingInstance) :
    minimaxApprovalVotingDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimaxApprovalVotingFeasible i := by
  simp [minimaxApprovalVotingDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MinimaxApprovalVotingInstance

/-- Two candidates, the single vote `10`, committee size `1`, distance `0`. -/
private abbrev yes : MinimaxApprovalVotingInstance := (2, [[true, false]], 1, 0)

/-- One candidate, the votes `1` and `0`, committee size `1`, distance `0`. -/
private abbrev no : MinimaxApprovalVotingInstance := (1, [[true], [false]], 1, 0)

/-- The committee `10` equals the vote. -/
private theorem yes_feasible : MinimaxApprovalVotingFeasible yes :=
  ⟨![true, false], by decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : minimaxApprovalVotingDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- A committee at distance `0` from both votes would equal both `1` and `0`. -/
private theorem no_infeasible : ¬ MinimaxApprovalVotingFeasible no := by
  unfold MinimaxApprovalVotingFeasible
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ minimaxApprovalVotingDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [minimaxApprovalVotingDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A committee larger than the number of candidates is impossible. -/
example : ¬ MinimaxApprovalVotingFeasible ((1, [[true]], 2, 5) : Inst) := by
  unfold MinimaxApprovalVotingFeasible
  decide

/-- A short vote reads as `false` beyond its length: `[true]` with two candidates is the vote
`10`, so the instance is feasible, but it is malformed. -/
example : MinimaxApprovalVotingFeasible ((2, [[true]], 1, 0) : Inst) ∧
    minimaxApprovalVotingDec (bitEncode ((2, [[true]], 1, 0) : Inst)) = false := by
  have hw : ¬ WellFormed ((2, [[true]], 1, 0) : Inst) := by unfold WellFormed; decide
  exact ⟨⟨![true, false], by decide, by decide⟩,
    by simp [minimaxApprovalVotingDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimaxApprovalVotingDec [true] = false := by
  have h : bitDecode (α := MinimaxApprovalVotingInstance) [true] = none := rfl
  simp [minimaxApprovalVotingDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting
