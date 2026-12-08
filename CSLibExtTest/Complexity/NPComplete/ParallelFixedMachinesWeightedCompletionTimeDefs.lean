/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTimeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime

open SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeInstance
    SchedulingToMinimizeWeightedCompletionTimeFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (m : ℕ) (i : SchedulingToMinimizeWeightedCompletionTimeInstance) :
    parallelFixedMachinesWeightedCompletionTimeDec m (bitEncode i) = true ↔
      WellFormed m i ∧ SchedulingToMinimizeWeightedCompletionTimeFeasible i := by
  simp [parallelFixedMachinesWeightedCompletionTimeDec, bitDecode_bitEncode]

open SchedulingToMinimizeWeightedCompletionTime (Task taskLength weight running
  weightedCompletionTime)

/-- `m` processors, two unit tasks of weight `1`, bound `K`. -/
private abbrev two (m K : ℕ) : SchedulingToMinimizeWeightedCompletionTimeInstance :=
  (m, [(1, 1), (1, 1)], K)

/-- On two processors both tasks run at `0`: weighted completion time `2`. -/
private theorem two_parallel : SchedulingToMinimizeWeightedCompletionTimeFeasible (two 2 2) :=
  ⟨fun _ => 0, fun _ => (Finset.card_le_univ _).trans (by simp), by
    unfold weightedCompletionTime taskLength weight; decide⟩

/-- On one processor the tasks start at different times, so the total is at least `3`. -/
private theorem two_serial : ¬ SchedulingToMinimizeWeightedCompletionTimeFeasible (two 1 2) := by
  rintro ⟨σ, hm, hK⟩
  have hne : σ ⟨0, by decide⟩ ≠ σ ⟨1, by decide⟩ := by
    intro he
    have := hm (σ ⟨0, by decide⟩)
    have hr : running (two 1 2) σ (σ ⟨0, by decide⟩) = Finset.univ := by
      ext t
      simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hl : taskLength (two 1 2) t = 1 := by fin_cases t <;> rfl
      rw [hl]
      fin_cases t
      · dsimp only; omega
      · dsimp only; omega
    rw [hr] at this
    exact absurd this (by decide)
  change ∑ t : Fin 2, (σ t + taskLength (two 1 2) t) * weight (two 1 2) t ≤ 2 at hK
  rw [Fin.sum_univ_two] at hK
  change (σ ⟨0, by decide⟩ + 1) * 1 + (σ ⟨1, by decide⟩ + 1) * 1 ≤ 2 at hK
  omega

/-- The decision problem for `m = 2` accepts `two 2 2`; for `m = 1` it rejects it, since the
instance has two processors. -/
example : parallelFixedMachinesWeightedCompletionTimeDec 2 (bitEncode (two 2 2)) = true ∧
    parallelFixedMachinesWeightedCompletionTimeDec 1 (bitEncode (two 2 2)) = false := by
  have hw : WellFormed 2 (two 2 2) := by
    unfold WellFormed SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide
  have hw1 : ¬ WellFormed 1 (two 2 2) := by
    unfold WellFormed SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide
  exact ⟨by simp [parallelFixedMachinesWeightedCompletionTimeDec, bitDecode_bitEncode, hw,
    two_parallel], by
      simp [parallelFixedMachinesWeightedCompletionTimeDec, bitDecode_bitEncode, hw1]⟩

/-- It rejects the encoding of the well-formed one-processor instance `two 1 2`. -/
example : WellFormed 1 (two 1 2) ∧
    parallelFixedMachinesWeightedCompletionTimeDec 1 (bitEncode (two 1 2)) = false := by
  refine ⟨by unfold WellFormed SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide, ?_⟩
  simp [parallelFixedMachinesWeightedCompletionTimeDec, bitDecode_bitEncode, two_serial]

/-- Malformed: a task of weight `0`, which costs nothing, so the instance is feasible. -/
example : SchedulingToMinimizeWeightedCompletionTimeFeasible (1, [(1, 0)], 1) ∧
    ¬ WellFormed 1 (1, [(1, 0)], 1) := by
  refine ⟨⟨fun _ => 0, fun _ => (Finset.card_le_univ _).trans (by simp), by
    unfold weightedCompletionTime taskLength weight; decide⟩, ?_⟩
  unfold WellFormed SchedulingToMinimizeWeightedCompletionTime.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (m : ℕ) : parallelFixedMachinesWeightedCompletionTimeDec m [true] = false := by
  have h : bitDecode (α := SchedulingToMinimizeWeightedCompletionTimeInstance) [true] = none := rfl
  simp [parallelFixedMachinesWeightedCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime
