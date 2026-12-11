/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs

open MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs
  (UniformMachinesWeightedLateJobsInstance UniformMachinesWeightedLateJobsFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (m : ℕ) (i : UniformMachinesWeightedLateJobsInstance) :
    parallelMachinesWeightedLateJobsDec m (bitEncode i) = true ↔
      WellFormed m i ∧ UniformMachinesWeightedLateJobsFeasible i := by
  simp [parallelMachinesWeightedLateJobsDec, bitDecode_bitEncode]

open MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs (dueDate weight)
open MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan
  (completion IsNonOverlapping)
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
  (toMultiprocessorScheduling speed)
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling (Task taskLength)

/-- `n` unit jobs due at `1` with weight `w`, `m` machines of speed `1`, late-weight bound `1`. -/
private abbrev unit (n m w : ℕ) : UniformMachinesWeightedLateJobsInstance :=
  (((List.replicate n 1, List.replicate m (1, 1), 1), List.replicate n 1), List.replicate n w)

/-- On a speed-`1` machine a unit job completes one time unit after it starts. -/
private theorem completion_unit (n m w : ℕ)
    (μ : Task (toMultiprocessorScheduling (unit n m w).1.1) → Fin (unit n m w).1.1.2.1.length)
    (S : Task (toMultiprocessorScheduling (unit n m w).1.1) → ℚ) (t) :
    completion (unit n m w).1.1 μ S t = S t + 1 := by
  have hl : taskLength (toMultiprocessorScheduling (unit n m w).1.1) t = 1 := by
    simp only [taskLength, toMultiprocessorScheduling]
    exact List.eq_of_mem_replicate (List.get_mem _ _)
  have hs : speed (unit n m w).1.1 (μ t) = 1 := by
    simp [speed]
  rw [completion, hl, hs]
  norm_num

/-- One job started at `0` completes at its due date `1`, so nothing is late. -/
private theorem one_feasible : UniformMachinesWeightedLateJobsFeasible (unit 1 1 1) := by
  refine ⟨fun _ => ⟨0, by simp⟩, fun _ => 0, fun t u h => absurd (Fin.ext (by
    have := t.isLt; have := u.isLt; simp [toMultiprocessorScheduling] at *; omega)) h,
    fun _ => le_rfl, ?_⟩
  rw [Finset.filter_false_of_mem fun t _ => ?_]
  · simp
  · rw [completion_unit]
    obtain ⟨k, hk⟩ := t
    change k < _ at hk
    simp only [toMultiprocessorScheduling, List.length_replicate] at hk
    interval_cases k
    simp [dueDate]

/-- Two machines run two weight-`2` jobs side by side, both on time. -/
example : UniformMachinesWeightedLateJobsFeasible (unit 2 2 2) := by
  refine ⟨fun t => ⟨t, by simpa [toMultiprocessorScheduling] using t.isLt⟩, fun _ => 0,
    fun t u h e => absurd (Fin.ext (congrArg Fin.val e)) h, fun _ => le_rfl, ?_⟩
  rw [Finset.filter_false_of_mem fun t _ => ?_]
  · simp
  · rw [completion_unit]
    obtain ⟨k, hk⟩ := t
    change k < _ at hk
    simp only [toMultiprocessorScheduling, List.length_replicate] at hk
    interval_cases k <;> simp [dueDate]

/-- On one machine one of the two jobs completes at `2` or later, late, and its weight `2` exceeds
`1`. -/
private theorem two_late : ¬ UniformMachinesWeightedLateJobsFeasible (unit 2 1 2) := by
  rintro ⟨μ, S, hno, hS, hK⟩
  have hμ : μ ⟨0, by decide⟩ = μ ⟨1, by decide⟩ :=
    Fin.ext (by have := (μ ⟨0, by decide⟩).isLt; have := (μ ⟨1, by decide⟩).isLt
                change _ < 1 at *; omega)
  have h := hno ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) hμ
  rw [completion_unit, completion_unit] at h
  have s0 := hS ⟨0, by decide⟩
  have s1 := hS ⟨1, by decide⟩
  have late : ∃ t, (dueDate (unit 2 1 2) t : ℚ) < completion (unit 2 1 2).1.1 μ S t := by
    rcases h with h | h
    · exact ⟨⟨1, by decide⟩, by rw [completion_unit]; simp [dueDate]; linarith⟩
    · exact ⟨⟨0, by decide⟩, by rw [completion_unit]; simp [dueDate]; linarith⟩
  obtain ⟨t, ht⟩ := late
  have := (Finset.single_le_sum (f := fun t => weight (unit 2 1 2) t) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)).trans hK
  have hw : weight (unit 2 1 2) t = 2 := by
    obtain ⟨k, hk⟩ := t
    change k < 2 at hk
    interval_cases k <;> rfl
  change weight (unit 2 1 2) t ≤ 1 at this
  omega

/-- The decision problem for `m = 1` accepts `unit 1 1 1`; for `m = 2` it rejects it. -/
example : parallelMachinesWeightedLateJobsDec 1 (bitEncode (unit 1 1 1)) = true ∧
    parallelMachinesWeightedLateJobsDec 2 (bitEncode (unit 1 1 1)) = false := by
  have hw : WellFormed 1 (unit 1 1 1) := by
    unfold WellFormed UniformMachinesWeightedLateJobs.WellFormed
      UniformMachinesReleaseMakespan.WellFormed; decide
  have hw2 : ¬ WellFormed 2 (unit 1 1 1) := by
    unfold WellFormed UniformMachinesWeightedLateJobs.WellFormed
      UniformMachinesReleaseMakespan.WellFormed; decide
  exact ⟨by simp [parallelMachinesWeightedLateJobsDec, bitDecode_bitEncode, hw, one_feasible],
    by simp [parallelMachinesWeightedLateJobsDec, bitDecode_bitEncode, hw2]⟩

/-- It rejects the encoding of the well-formed one-machine instance `unit 2 1 2`. -/
example : WellFormed 1 (unit 2 1 2) ∧
    parallelMachinesWeightedLateJobsDec 1 (bitEncode (unit 2 1 2)) = false := by
  refine ⟨by
    unfold WellFormed UniformMachinesWeightedLateJobs.WellFormed
      UniformMachinesReleaseMakespan.WellFormed; decide, ?_⟩
  simp [parallelMachinesWeightedLateJobsDec, bitDecode_bitEncode, two_late]

/-- Malformed: a machine of speed `2`, which is not an identical machine. -/
example : ¬ WellFormed 1 ((([1], [(2, 1)], 1), [1]), [1]) := by
  unfold WellFormed UniformMachinesWeightedLateJobs.WellFormed
    UniformMachinesReleaseMakespan.WellFormed; decide

/-- Malformed: the weight `0`. -/
example : ¬ WellFormed 1 (unit 2 1 0) := by
  unfold WellFormed UniformMachinesWeightedLateJobs.WellFormed
    UniformMachinesReleaseMakespan.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (m : ℕ) : parallelMachinesWeightedLateJobsDec m [true] = false := by
  have h : bitDecode (α := UniformMachinesWeightedLateJobsInstance) [true] = none := rfl
  simp [parallelMachinesWeightedLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs
