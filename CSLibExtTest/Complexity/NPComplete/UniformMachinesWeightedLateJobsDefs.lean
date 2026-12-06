/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobsDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling (Task)
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
  (toMultiprocessorScheduling)
open MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan
  (UniformMachinesReleaseMakespanInstance completion IsNonOverlapping)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (m : ℕ) (i : UniformMachinesWeightedLateJobsInstance) :
    uniformMachinesWeightedLateJobsDec m (bitEncode i) = true ↔
      WellFormed m i ∧ UniformMachinesWeightedLateJobsFeasible i := by
  simp [uniformMachinesWeightedLateJobsDec, bitDecode_bitEncode]

open MultiprocessorSchedulingSpeedFactors (MultiprocessorSchedulingSpeedFactorsInstance speed)
open MultiprocessorScheduling (taskLength)

/-- Short name for the instance type. -/
private abbrev Inst : Type := UniformMachinesWeightedLateJobsInstance

/-- One machine never overlaps two different jobs when there is only one job. -/
private theorem one_job (i : MultiprocessorSchedulingSpeedFactorsInstance) (h : i.1.length = 1)
    (μ : Task (toMultiprocessorScheduling i) → Fin i.2.1.length)
    (S : Task (toMultiprocessorScheduling i) → ℚ) : IsNonOverlapping i μ S := by
  intro t u htu _
  have ht := t.2
  have hu := u.2
  change (t : ℕ) < i.1.length at ht
  change (u : ℕ) < i.1.length at hu
  exact absurd (Fin.ext (by omega)) htu

/-- With one job, a sum over the jobs is its value at that job. -/
private theorem sum_one {M : Type} [AddCommMonoid M]
    {i : MultiprocessorSchedulingSpeedFactorsInstance} (h : i.1.length = 1)
    (f : Task (toMultiprocessorScheduling i) → M) :
    ∑ t, f t = f ⟨0, by simp [toMultiprocessorScheduling, h]⟩ :=
  Fintype.sum_eq_single _ fun x hx => absurd (Fin.ext (by
    have := x.2
    change _ < i.1.length at this
    simp only
    omega)) hx

/-- A job of length `2`, due at `1`, weight `1`, on one machine of speed `2 / 1`, bound `1`. -/
private abbrev yes : Inst := ((([2], [(2, 1)], 1), [1]), [1])

/-- A job of length `2`, due at `1`, weight `2`, on one machine of speed `1 / 1`, bound `1`. -/
private abbrev no : Inst := ((([2], [(1, 1)], 1), [1]), [2])

/-- A job of length `2`, due at `0`, weight `1`, on one machine of speed `2 / 1`, bound `1`. -/
private abbrev dueZero : Inst := ((([2], [(2, 1)], 1), [0]), [1])

/-- At speed `2` the job completes at `1`, on time: no late weight. -/
private theorem yes_feasible : UniformMachinesWeightedLateJobsFeasible yes := by
  refine ⟨fun _ => 0, fun _ => 0, one_job _ rfl _ _, fun _ => le_rfl, ?_⟩
  have hsp : ∀ p, speed yes.1.1 p = 2 := by
    intro p
    fin_cases p
    norm_num [speed]
  have hl : ∀ t, taskLength (toMultiprocessorScheduling yes.1.1) t = 2 := by
    intro t
    fin_cases t
    rfl
  have hd : ∀ t, dueDate yes t = 1 := by
    intro t
    fin_cases t
    rfl
  rw [Finset.sum_filter, sum_one rfl]
  simp only [completion, hsp, hl, hd]
  norm_num

/-- The decision problem with one machine accepts `yes`. -/
example : uniformMachinesWeightedLateJobsDec 1 (bitEncode yes) = true := by
  have hw : WellFormed 1 yes :=
    by unfold WellFormed UniformMachinesReleaseMakespan.WellFormed; decide
  simp [uniformMachinesWeightedLateJobsDec, bitDecode_bitEncode, hw, yes_feasible]

/-- At speed `1` the job completes at `2` or later, after its due date `1`, so its weight `2`
counts, above the bound `1`. -/
private theorem no_infeasible : ¬ UniformMachinesWeightedLateJobsFeasible no := by
  rintro ⟨μ, S, -, h0, hK⟩
  have hsp : ∀ p, speed no.1.1 p = 1 := by
    intro p
    fin_cases p
    norm_num [speed]
  have hl : ∀ t, taskLength (toMultiprocessorScheduling no.1.1) t = 2 := by
    intro t
    fin_cases t
    rfl
  have hd : ∀ t, dueDate no t = 1 := by
    intro t
    fin_cases t
    rfl
  have hw : ∀ t, weight no t = 2 := by
    intro t
    fin_cases t
    rfl
  have hs := h0 ⟨0, by decide⟩
  rw [Finset.sum_filter, sum_one rfl] at hK
  simp only [completion, hsp, hl, hd, hw] at hK
  have hlate : ((1 : ℕ) : ℚ) < S ⟨0, by decide⟩ + ((2 : ℕ) : ℚ) / 1 := by
    norm_num
    linarith
  simp only [hlate, ↓reduceIte] at hK
  revert hK
  decide

/-- It rejects the well-formed instance `no` for one machine. -/
example : WellFormed 1 no ∧ uniformMachinesWeightedLateJobsDec 1 (bitEncode no) = false := by
  refine ⟨by unfold WellFormed UniformMachinesReleaseMakespan.WellFormed; decide, ?_⟩
  simp [uniformMachinesWeightedLateJobsDec, bitDecode_bitEncode, no_infeasible]

/-- A due date `0` is malformed; the job is then late, but its weight `1` is within the bound
`1`, so the instance is feasible. -/
example : UniformMachinesWeightedLateJobsFeasible dueZero ∧ ¬ WellFormed 1 dueZero := by
  have hn : ¬ WellFormed 1 dueZero :=
    by unfold WellFormed UniformMachinesReleaseMakespan.WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, one_job _ rfl _ _, fun _ => le_rfl, ?_⟩, hn⟩
  have hw : ∀ t, weight dueZero t = 1 := by
    intro t
    fin_cases t
    rfl
  rw [Finset.sum_filter, sum_one rfl, hw]
  split_ifs <;> decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (m : ℕ) : uniformMachinesWeightedLateJobsDec m [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [uniformMachinesWeightedLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobs
