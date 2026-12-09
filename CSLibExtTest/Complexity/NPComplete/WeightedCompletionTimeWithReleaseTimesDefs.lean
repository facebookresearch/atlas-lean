/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit tasks released at `0` with weight `1`; bound `K`. -/
private abbrev twoTasks (K : ℕ) : WeightedCompletionTimeWithReleaseTimesInstance :=
  ([(1, 0, 1), (1, 0, 1)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : WeightedCompletionTimeWithReleaseTimesInstance) :
    weightedCompletionTimeWithReleaseTimesDec (bitEncode i) = true ↔
      WellFormed i ∧ WeightedCompletionTimeWithReleaseTimesFeasible i := by
  simp [weightedCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode]

/-- The accessors read the length, release time and weight of a task. -/
example : taskLength ([(2, 3, 4)], 1) ⟨0, by decide⟩ = 2 ∧
    releaseTime ([(2, 3, 4)], 1) ⟨0, by decide⟩ = 3 ∧
    weight ([(2, 3, 4)], 1) ⟨0, by decide⟩ = 4 := ⟨rfl, rfl, rfl⟩

/-- Task `t` starts at time `t`: weighted completion `1 + 2 = 3`. -/
private theorem twoTasks_three_feasible :
    WeightedCompletionTimeWithReleaseTimesFeasible (twoTasks 3) :=
  ⟨fun t => t.1, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩

/-- Bound `2` needs both tasks at time `0`, which a one-to-one schedule forbids. -/
private theorem twoTasks_two_infeasible :
    ¬ WeightedCompletionTimeWithReleaseTimesFeasible (twoTasks 2) := by
  rintro ⟨σ, ⟨hinj, -⟩, -, hsum⟩
  change ∑ t : Fin 2, weight (twoTasks 2) t * (σ t + taskLength (twoTasks 2) t) ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change 1 * (σ 0 + 1) + 1 * (σ 1 + 1) ≤ 2 at hsum
  exact absurd (hinj (a₁ := 0) (a₂ := 1) (by omega)) (by decide)

/-- A task cannot start before its release time: released at `2`, a unit task of weight `1`
completes at `3`, so the bound `2` fails. -/
example : ¬ WeightedCompletionTimeWithReleaseTimesFeasible ([(1, 2, 1)], 2) := by
  rintro ⟨σ, -, hr, hsum⟩
  have r := hr ⟨0, by decide⟩
  change ∑ t : Fin 1, weight ([(1, 2, 1)], 2) t * (σ t + taskLength ([(1, 2, 1)], 2) t) ≤ 2
    at hsum
  rw [Fin.sum_univ_one] at hsum
  change 1 * (σ 0 + 1) ≤ 2 at hsum
  change 2 ≤ σ 0 at r
  omega

/-- The decision problem accepts the encoding of `twoTasks 3`. -/
example : weightedCompletionTimeWithReleaseTimesDec (bitEncode (twoTasks 3)) = true := by
  have hw : WellFormed (twoTasks 3) := by unfold WellFormed; decide
  simp [weightedCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, hw,
    twoTasks_three_feasible]

/-- It rejects the encoding of the well-formed instance `twoTasks 2`. -/
example : WellFormed (twoTasks 2) ∧
    weightedCompletionTimeWithReleaseTimesDec (bitEncode (twoTasks 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [weightedCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, twoTasks_two_infeasible]

/-- Malformed but feasible: a task of weight `0` costs nothing, and the decision problem rejects
it only through `WellFormed`. -/
example : WeightedCompletionTimeWithReleaseTimesFeasible ([(1, 0, 0)], 1) ∧
    weightedCompletionTimeWithReleaseTimesDec
      (bitEncode (([(1, 0, 0)], 1) : WeightedCompletionTimeWithReleaseTimesInstance)) =
        false := by
  have hw : ¬ WellFormed (([(1, 0, 0)], 1) : WeightedCompletionTimeWithReleaseTimesInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩, ?_⟩
  simp [weightedCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of length `0`, or the bound `0` (which the empty instance meets). -/
example : ¬ WellFormed (([(0, 0, 1)], 1) : WeightedCompletionTimeWithReleaseTimesInstance) ∧
    ¬ WellFormed (([], 0) : WeightedCompletionTimeWithReleaseTimesInstance) ∧
    WeightedCompletionTimeWithReleaseTimesFeasible ([], 0) :=
  ⟨by unfold WellFormed; decide, by unfold WellFormed; decide,
    ⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : weightedCompletionTimeWithReleaseTimesDec [true] = false := by
  have h : bitDecode (α := WeightedCompletionTimeWithReleaseTimesInstance) [true] = none := rfl
  simp [weightedCompletionTimeWithReleaseTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes
