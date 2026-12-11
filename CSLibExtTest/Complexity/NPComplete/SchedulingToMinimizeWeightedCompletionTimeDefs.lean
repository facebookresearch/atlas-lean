/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SchedulingToMinimizeWeightedCompletionTimeInstance) :
    schedulingToMinimizeWeightedCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ SchedulingToMinimizeWeightedCompletionTimeFeasible i := by
  simp [schedulingToMinimizeWeightedCompletionTimeDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := SchedulingToMinimizeWeightedCompletionTimeInstance

/-- If every task ends by `H` and at most `m` tasks run at each time before `H`, at most `m` run
at every time. -/
private theorem running_le (i : Inst) (σ : Task i → ℕ) (H : ℕ)
    (hH : ∀ t, σ t + taskLength i t ≤ H) (hsmall : ∀ u < H, (running i σ u).card ≤ i.1) :
    ∀ u, (running i σ u).card ≤ i.1 := by
  intro u
  by_cases hu : u < H
  · exact hsmall u hu
  · have : running i σ u = ∅ :=
      Finset.filter_eq_empty_iff.2 fun t _ h => by have := hH t; omega
    simp [this]

/-- One processor, two tasks of length `1` and weight `1`, and bound `3`. -/
private abbrev two : Inst := (1, [(1, 1), (1, 1)], 3)

/-- The same tasks with bound `2`. -/
private abbrev twoTight : Inst := (1, [(1, 1), (1, 1)], 2)

/-- Starting the tasks at `0` and `1` gives completion times `1` and `2`. -/
example : weightedCompletionTime two (fun t => t) = 3 := by decide

/-- Run task `0` at time `0` and task `1` at time `1`: weighted completion time `1 + 2 = 3`. -/
private theorem two_feasible : SchedulingToMinimizeWeightedCompletionTimeFeasible two :=
  ⟨fun t => t, running_le _ _ 2 (by decide) (by decide), by decide⟩

/-- The decision problem accepts `two`. -/
example : schedulingToMinimizeWeightedCompletionTimeDec (bitEncode two) = true := by
  have hw : WellFormed two := by unfold WellFormed; decide
  simp [schedulingToMinimizeWeightedCompletionTimeDec, bitDecode_bitEncode, hw, two_feasible]

/-- Each task completes at time `1` or later, so total `2` needs both at time `0`, which needs two
processors. -/
private theorem twoTight_infeasible :
    ¬ SchedulingToMinimizeWeightedCompletionTimeFeasible twoTight := by
  rintro ⟨σ, hcap, hsum⟩
  have h0 : σ 0 = 0 ∧ σ 1 = 0 := by
    change ∑ t : Fin 2, (σ t + taskLength twoTight t) * weight twoTight t ≤ 2 at hsum
    simp only [Fin.sum_univ_two] at hsum
    have e : ∀ t, taskLength twoTight t = 1 ∧ weight twoTight t = 1 := by decide
    rw [(e 0).1, (e 0).2, (e 1).1, (e 1).2] at hsum
    omega
  have hc := hcap 0
  have : running twoTight σ 0 = Finset.univ := by
    ext t
    fin_cases t <;> simp [running, taskLength, h0.1, h0.2]
  rw [this] at hc
  revert hc
  decide

/-- It rejects the well-formed instance `twoTight`. -/
example : WellFormed twoTight ∧
    schedulingToMinimizeWeightedCompletionTimeDec (bitEncode twoTight) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [schedulingToMinimizeWeightedCompletionTimeDec, bitDecode_bitEncode, twoTight_infeasible]

/-- A task of length `0` never runs and adds `0` to the total, so the instance is feasible, but it
is malformed. -/
example : SchedulingToMinimizeWeightedCompletionTimeFeasible ((1, [(0, 1)], 1) : Inst) ∧
    ¬ WellFormed ((1, [(0, 1)], 1) : Inst) := by
  refine ⟨⟨fun _ => 0, running_le _ _ 0 (by decide) (by decide), by decide⟩, ?_⟩
  unfold WellFormed; decide

/-- Malformed: no processors, a weight `0`, or the bound `0`. -/
example : ¬ WellFormed ((0, [(1, 1)], 5) : Inst) ∧
    ¬ WellFormed ((1, [(1, 0)], 5) : Inst) ∧ ¬ WellFormed ((1, [(1, 1)], 0) : Inst) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : schedulingToMinimizeWeightedCompletionTimeDec [true] = false := by
  have h : bitDecode (α := SchedulingToMinimizeWeightedCompletionTimeInstance) [true] = none := rfl
  simp [schedulingToMinimizeWeightedCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime
