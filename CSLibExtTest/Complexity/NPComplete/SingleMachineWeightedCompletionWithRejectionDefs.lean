/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejectionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejection

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SingleMachineWeightedCompletionWithRejectionInstance) :
    singleMachineWeightedCompletionWithRejectionDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleMachineWeightedCompletionWithRejectionFeasible i := by
  simp [singleMachineWeightedCompletionWithRejectionDec, bitDecode_bitEncode]

/-- One job of processing time `1`, weight `1` and rejection penalty `e`, and the bound `K`. -/
private abbrev oneJob (e K : ℕ) : SingleMachineWeightedCompletionWithRejectionInstance :=
  ([(1, 1, e)], K)

/-- The empty set of accepted jobs has the empty schedule. -/
private theorem empty_schedule (i : SingleMachineWeightedCompletionWithRejectionInstance)
    (σ : Job i → ℕ) :
    IsOneProcessorSchedule (fun k => processingTime i ((∅ : Finset (Job i)).orderEmbOfFin rfl k))
      (fun k => σ ((∅ : Finset (Job i)).orderEmbOfFin rfl k)) :=
  ⟨fun a => absurd a.2 (by simp), fun t => absurd t.2 (by simp)⟩

/-- Rejecting the job costs its penalty `1`. -/
private theorem oneJob_reject_feasible :
    SingleMachineWeightedCompletionWithRejectionFeasible (oneJob 1 1) :=
  ⟨∅, fun _ => 0, empty_schedule (oneJob 1 1) (fun _ => 0), by unfold penalty; decide⟩

/-- Accepting the job costs at least `1`, rejecting it costs `2`, both above the bound `0`. -/
private theorem oneJob_infeasible :
    ¬ SingleMachineWeightedCompletionWithRejectionFeasible (oneJob 2 0) := by
  rintro ⟨S, σ, -, hs⟩
  dsimp only at hs
  by_cases h0 : (0 : Job (oneJob 2 0)) ∈ S
  · have h := Finset.single_le_sum
      (f := fun j => weight (oneJob 2 0) j * (σ j + processingTime (oneJob 2 0) j))
      (fun _ _ => Nat.zero_le _) h0
    change 1 * (σ 0 + 1) ≤ _ at h
    omega
  · have h := Finset.single_le_sum (f := fun j => penalty (oneJob 2 0) j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr h0)
    change 2 ≤ _ at h
    omega

/-- The decision problem accepts the encoding of `oneJob 1 1`. -/
example : singleMachineWeightedCompletionWithRejectionDec (bitEncode (oneJob 1 1)) = true := by
  have hw : WellFormed (oneJob 1 1) := by unfold WellFormed; decide
  simp [singleMachineWeightedCompletionWithRejectionDec, bitDecode_bitEncode, hw,
    oneJob_reject_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 2 0`. -/
example : WellFormed (oneJob 2 0) ∧
    singleMachineWeightedCompletionWithRejectionDec (bitEncode (oneJob 2 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [singleMachineWeightedCompletionWithRejectionDec, bitDecode_bitEncode, oneJob_infeasible]

/-- Malformed: processing time `0`. Rejecting the job at penalty `0`, the feasibility predicate
alone accepts the bound `0`. -/
example : SingleMachineWeightedCompletionWithRejectionFeasible ([(0, 1, 0)], 0) ∧
    ¬ WellFormed (([(0, 1, 0)], 0) : SingleMachineWeightedCompletionWithRejectionInstance) ∧
    singleMachineWeightedCompletionWithRejectionDec
      (bitEncode (([(0, 1, 0)], 0) : SingleMachineWeightedCompletionWithRejectionInstance)) =
      false := by
  have hw :
      ¬ WellFormed (([(0, 1, 0)], 0) : SingleMachineWeightedCompletionWithRejectionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨∅, fun _ => 0, empty_schedule ([(0, 1, 0)], 0) (fun _ => 0), by unfold penalty; decide⟩,
    hw, ?_⟩
  simp [singleMachineWeightedCompletionWithRejectionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleMachineWeightedCompletionWithRejectionDec [true] = false := by
  have h : bitDecode (α := SingleMachineWeightedCompletionWithRejectionInstance) [true] = none :=
    rfl
  simp [singleMachineWeightedCompletionWithRejectionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejection
