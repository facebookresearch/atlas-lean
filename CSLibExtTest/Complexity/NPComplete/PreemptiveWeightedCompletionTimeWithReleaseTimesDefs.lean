/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes

open WeightedCompletionTimeWithReleaseTimes
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : WeightedCompletionTimeWithReleaseTimesInstance) :
    preemptiveWeightedCompletionTimeWithReleaseTimesDec (bitEncode i) = true ↔
      WellFormed i ∧ PreemptiveWeightedCompletionTimeWithReleaseTimesFeasible i := by
  simp [preemptiveWeightedCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode]

/-- One task of length `1`, release time `r` and weight `1`, with bound `1`. -/
private abbrev oneTask (r : ℕ) : WeightedCompletionTimeWithReleaseTimesInstance :=
  ([(1, r, 1)], 1)

/-- Released at time `0`, the task runs in slot `[0, 1)` and completes at `1`. -/
private theorem oneTask_zero_feasible :
    PreemptiveWeightedCompletionTimeWithReleaseTimesFeasible (oneTask 0) :=
  ⟨fun _ => {0}, by unfold IsPreemptiveOneProcessorSchedule Pairwise; decide, by decide, by decide⟩

/-- Released at time `1`, the task completes at `2` or later, over the bound `1`. -/
private theorem oneTask_one_infeasible :
    ¬ PreemptiveWeightedCompletionTimeWithReleaseTimesFeasible (oneTask 1) := by
  rintro ⟨S, ⟨hc, -⟩, hr, hs⟩
  have h1 : (S 0).card = 1 := hc 0
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (S 0).card)
  have hru : 1 ≤ u := hr 0 u hu
  have hsup : u ≤ (S 0).sup id := Finset.le_sup (f := id) hu
  have h := (Finset.single_le_sum
    (f := fun t => weight (oneTask 1) t * completionTime S t)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans hs
  change 1 * ((S 0).sup id + 1) ≤ 1 at h
  omega

/-- The decision problem accepts the encoding of `oneTask 0`. -/
example : preemptiveWeightedCompletionTimeWithReleaseTimesDec (bitEncode (oneTask 0)) = true := by
  have hw : WellFormed (oneTask 0) := by unfold WellFormed; decide
  simp [preemptiveWeightedCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, hw,
    oneTask_zero_feasible]

/-- It rejects the encoding of the well-formed instance `oneTask 1`. -/
example : WellFormed (oneTask 1) ∧
    preemptiveWeightedCompletionTimeWithReleaseTimesDec (bitEncode (oneTask 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [preemptiveWeightedCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode,
    oneTask_one_infeasible]

/-- Malformed: a task of weight `0`. The schedule predicate alone accepts it, the decision
problem rejects it. -/
example :
    PreemptiveWeightedCompletionTimeWithReleaseTimesFeasible ([(1, 0, 0)], 1) ∧
      ¬ WellFormed (([(1, 0, 0)], 1) : WeightedCompletionTimeWithReleaseTimesInstance) ∧
      preemptiveWeightedCompletionTimeWithReleaseTimesDec
        (bitEncode (([(1, 0, 0)], 1) : WeightedCompletionTimeWithReleaseTimesInstance)) =
        false := by
  have hw : ¬ WellFormed (([(1, 0, 0)], 1) : WeightedCompletionTimeWithReleaseTimesInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => {0}, by unfold IsPreemptiveOneProcessorSchedule Pairwise; decide, by decide,
    by decide⟩, hw, ?_⟩
  simp [preemptiveWeightedCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of length `0`. -/
example : ¬ WellFormed (([(0, 0, 1)], 1) : WeightedCompletionTimeWithReleaseTimesInstance) := by
  unfold WellFormed; decide

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed (([(1, 0, 1)], 0) : WeightedCompletionTimeWithReleaseTimesInstance) := by
  unfold WellFormed; decide

/-- Preemption: slots `{0, 2}` and `{1}` process two tasks without overlap. -/
example : IsPreemptiveOneProcessorSchedule ![2, 1] ![{0, 2}, {1}] := by
  unfold IsPreemptiveOneProcessorSchedule Pairwise; decide

/-- Two tasks sharing slot `1` are not a schedule. -/
example : ¬ IsPreemptiveOneProcessorSchedule ![2, 1] ![{0, 1}, {1}] := by
  unfold IsPreemptiveOneProcessorSchedule Pairwise; decide

/-- The completion time is one past the last slot. -/
example : completionTime ![({0, 2} : Finset ℕ), {1}] 0 = 3 := by decide

/-- Convention: a task with no slots has completion time `1`, the supremum of `∅` being `0`. -/
example : completionTime ![(∅ : Finset ℕ)] 0 = 1 := by decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : preemptiveWeightedCompletionTimeWithReleaseTimesDec [true] = false := by
  have h : bitDecode (α := WeightedCompletionTimeWithReleaseTimesInstance) [true] = none := rfl
  simp [preemptiveWeightedCompletionTimeWithReleaseTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes
