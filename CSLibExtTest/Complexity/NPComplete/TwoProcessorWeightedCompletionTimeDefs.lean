/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTime

open SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeInstance
    SchedulingToMinimizeWeightedCompletionTimeFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SchedulingToMinimizeWeightedCompletionTimeInstance) :
    twoProcessorWeightedCompletionTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ SchedulingToMinimizeWeightedCompletionTimeFeasible i := by
  simp [twoProcessorWeightedCompletionTimeDec, bitDecode_bitEncode]

open SchedulingToMinimizeWeightedCompletionTime (Task taskLength weight running)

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

/-- Two processors, two unit tasks of weight `1`, bound `2`. -/
private abbrev yes : Inst := (2, [(1, 1), (1, 1)], 2)

/-- Two processors, three unit tasks of weight `1`, bound `3`. -/
private abbrev no : Inst := (2, [(1, 1), (1, 1), (1, 1)], 3)

/-- Both tasks at time `0`, one per processor. -/
private theorem yes_feasible : SchedulingToMinimizeWeightedCompletionTimeFeasible yes :=
  ⟨fun _ => 0, running_le _ _ 1 (by decide) (by decide), by decide⟩

/-- The decision problem accepts `yes`. -/
example : twoProcessorWeightedCompletionTimeDec (bitEncode yes) = true := by
  have hw : WellFormed yes :=
    ⟨by unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide, rfl⟩
  simp [twoProcessorWeightedCompletionTimeDec, bitDecode_bitEncode, hw, yes_feasible]

/-- Bound `3` puts all three tasks at time `0`, which needs three processors. -/
private theorem no_infeasible : ¬ SchedulingToMinimizeWeightedCompletionTimeFeasible no := by
  rintro ⟨σ, hcap, hsum⟩
  have e : ∀ t, taskLength no t = 1 ∧ weight no t = 1 := by decide
  have hz : ∀ t, σ t = 0 := by
    change ∑ t : Fin 3, (σ t + taskLength no t) * weight no t ≤ 3 at hsum
    simp only [Fin.sum_univ_three, (e 0).1, (e 0).2, (e 1).1, (e 1).2, (e 2).1, (e 2).2] at hsum
    intro t
    fin_cases t <;> simp <;> omega
  have hc := hcap 0
  have : running no σ 0 = Finset.univ := by
    ext t
    simp [running, hz t, (e t).1]
  rw [this] at hc
  revert hc
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ twoProcessorWeightedCompletionTimeDec (bitEncode no) = false := by
  refine ⟨⟨by unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide, rfl⟩, ?_⟩
  simp [twoProcessorWeightedCompletionTimeDec, bitDecode_bitEncode, no_infeasible]

/-- One processor is not two: the instance is feasible and well formed for the parent, but
rejected. -/
example : SchedulingToMinimizeWeightedCompletionTime.WellFormed ((1, [(1, 1)], 1) : Inst) ∧
    SchedulingToMinimizeWeightedCompletionTimeFeasible ((1, [(1, 1)], 1) : Inst) ∧
    ¬ WellFormed ((1, [(1, 1)], 1) : Inst) :=
  ⟨by unfold SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide,
    ⟨fun _ => 0, running_le _ _ 1 (by decide) (by decide), by decide⟩,
    fun h => absurd h.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorWeightedCompletionTimeDec [true] = false := by
  have h : bitDecode (α := SchedulingToMinimizeWeightedCompletionTimeInstance) [true] = none := rfl
  simp [twoProcessorWeightedCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTime
