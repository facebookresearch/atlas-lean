/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimesDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TotalTardinessWithReleaseTimesInstance) :
    totalTardinessWithReleaseTimesDec (bitEncode i) = true ↔
      WellFormed i ∧ TotalTardinessWithReleaseTimesFeasible i := by
  simp [totalTardinessWithReleaseTimesDec, bitDecode_bitEncode]

/-- Two unit tasks released at `0` with deadlines `1` and `2`; bound `1`. -/
private abbrev onTime : TotalTardinessWithReleaseTimesInstance := ([(1, 0, 1), (1, 0, 2)], 1)

/-- A unit task released at `3` with deadline `1`; bound `1`. -/
private abbrev late : TotalTardinessWithReleaseTimesInstance := ([(1, 3, 1)], 1)

/-- Starting the tasks at `0` and `1` meets both deadlines. -/
private theorem onTime_feasible : TotalTardinessWithReleaseTimesFeasible onTime :=
  ⟨fun t => t, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩

/-- The task cannot start before `3`, so it completes at `4` or later: tardiness at least `3`. -/
private theorem late_infeasible : ¬ TotalTardinessWithReleaseTimesFeasible late := by
  rintro ⟨σ, -, hrel, hsum⟩
  have h3 : 3 ≤ σ ⟨0, by decide⟩ := hrel ⟨0, by decide⟩
  rw [Finset.filter_true_of_mem fun t _ => by
    have hd : deadline late t = 1 := by fin_cases t; rfl
    have hl : taskLength late t = 1 := by fin_cases t; rfl
    have hr : releaseTime late t = 3 := by fin_cases t; rfl
    have := hrel t
    omega] at hsum
  change ∑ t : Fin 1, (σ t + taskLength late t - deadline late t) ≤ 1 at hsum
  rw [Fin.sum_univ_one] at hsum
  change σ ⟨0, by decide⟩ + 1 - 1 ≤ 1 at hsum
  omega

/-- The decision problem accepts the encoding of `onTime`. -/
example : totalTardinessWithReleaseTimesDec (bitEncode onTime) = true := by
  have hw : WellFormed onTime := by unfold WellFormed; decide
  simp [totalTardinessWithReleaseTimesDec, bitDecode_bitEncode, hw, onTime_feasible]

/-- It rejects the encoding of the well-formed instance `late`. -/
example : WellFormed late ∧ totalTardinessWithReleaseTimesDec (bitEncode late) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [totalTardinessWithReleaseTimesDec, bitDecode_bitEncode, late_infeasible]

/-- Malformed: bound `0`. A schedule with no tardy task exists, so the feasibility predicate
alone accepts the instance; `WellFormed` is what rejects it. -/
example : TotalTardinessWithReleaseTimesFeasible ([(1, 0, 1)], 0) ∧
    ¬ WellFormed (([(1, 0, 1)], 0) : TotalTardinessWithReleaseTimesInstance) ∧
    totalTardinessWithReleaseTimesDec
      (bitEncode (([(1, 0, 1)], 0) : TotalTardinessWithReleaseTimesInstance)) = false := by
  have hw : ¬ WellFormed (([(1, 0, 1)], 0) : TotalTardinessWithReleaseTimesInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩, hw, ?_⟩
  simp [totalTardinessWithReleaseTimesDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of length `0`, and a deadline `0`. -/
example : ¬ WellFormed (([(0, 0, 1)], 1) : TotalTardinessWithReleaseTimesInstance) ∧
    ¬ WellFormed (([(1, 0, 0)], 1) : TotalTardinessWithReleaseTimesInstance) := by
  unfold WellFormed; decide

/-- Tardiness is summed, not counted: one task finishing `3` units late exceeds bound `2`,
though it is a single tardy task. -/
example : ¬ (∑ t ∈ Finset.univ.filter (fun t : Task ([(1, 0, 1)], 2) =>
      deadline ([(1, 0, 1)], 2) t < (fun _ => 3) t + taskLength ([(1, 0, 1)], 2) t),
      ((fun _ => 3) t + taskLength ([(1, 0, 1)], 2) t - deadline ([(1, 0, 1)], 2) t) ≤ 2) := by
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : totalTardinessWithReleaseTimesDec [true] = false := by
  have h : bitDecode (α := TotalTardinessWithReleaseTimesInstance) [true] = none := rfl
  simp [totalTardinessWithReleaseTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes
