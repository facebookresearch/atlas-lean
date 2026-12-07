/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UniformMachinesReleaseMakespanDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling (Task taskLength)
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
  (MultiprocessorSchedulingSpeedFactorsInstance toMultiprocessorScheduling speed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (m : ℕ) (i : UniformMachinesReleaseMakespanInstance) :
    uniformMachinesReleaseMakespanDec m (bitEncode i) = true ↔
      WellFormed m i ∧ UniformMachinesReleaseMakespanFeasible i := by
  simp [uniformMachinesReleaseMakespanDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := UniformMachinesReleaseMakespanInstance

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

/-- A job of length `2` on one machine of speed `2 / 1`, bound `1`, released at `0`. -/
private abbrev yes : Inst := (([2], [(2, 1)], 1), [0])

/-- A job of length `2` on one machine of speed `1 / 1`, bound `1`, released at `0`. -/
private abbrev no : Inst := (([2], [(1, 1)], 1), [0])

/-- The speed `(a, b)` is `a / b`. -/
example : speed (([1], [(1, 2)], 1) : MultiprocessorSchedulingSpeedFactorsInstance) 0 = 1 / 2 := by
  norm_num [speed]

/-- The processor count is the number of speed records, `0` for an empty list. -/
example : toMultiprocessorScheduling (([2], [], 1) : MultiprocessorSchedulingSpeedFactorsInstance) =
    ([2], 0, 1) := rfl

/-- A missing release date reads as `0`. -/
example : release ((([2], [(2, 1)], 1), []) : Inst) ⟨0, by decide⟩ = 0 := rfl

/-- Starting at `0` at speed `2`, the job completes at `2 / 2 = 1`. -/
private theorem yes_feasible : UniformMachinesReleaseMakespanFeasible yes := by
  refine ⟨fun _ => 0, fun _ => 0, one_job _ rfl _ _, fun t => ?_⟩
  fin_cases t
  norm_num [release, completion, speed, taskLength, toMultiprocessorScheduling]

/-- The decision problem with one machine accepts `yes`. -/
example : uniformMachinesReleaseMakespanDec 1 (bitEncode yes) = true := by
  have hw : WellFormed 1 yes := by unfold WellFormed; decide
  simp [uniformMachinesReleaseMakespanDec, bitDecode_bitEncode, hw, yes_feasible]

/-- At speed `1` the job takes `2` time units, past the bound `1`. -/
private theorem no_infeasible : ¬ UniformMachinesReleaseMakespanFeasible no := by
  rintro ⟨μ, S, -, h⟩
  obtain ⟨h1, h2⟩ := h ⟨0, by decide⟩
  have hμ : μ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
    have := (μ ⟨0, by decide⟩).2
    change _ < 1 at this
    exact Fin.ext (by simp only; omega)
  rw [completion, hμ] at h2
  norm_num [release, speed, taskLength, toMultiprocessorScheduling] at h1 h2
  linarith

/-- It rejects the well-formed instance `no` for one machine. -/
example : WellFormed 1 no ∧ uniformMachinesReleaseMakespanDec 1 (bitEncode no) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [uniformMachinesReleaseMakespanDec, bitDecode_bitEncode, no_infeasible]

/-- The machine count is fixed by the problem: `yes` has one speed, so the problem for two
machines rejects it. -/
example : uniformMachinesReleaseMakespanDec 2 (bitEncode yes) = false := by
  have hw : ¬ WellFormed 2 yes := by unfold WellFormed; decide
  simp [uniformMachinesReleaseMakespanDec, bitDecode_bitEncode, hw]

/-- Without its release date the instance is feasible (the date reads as `0`), but malformed. -/
example : UniformMachinesReleaseMakespanFeasible ((([2], [(2, 1)], 1), []) : Inst) ∧
    ¬ WellFormed 1 ((([2], [(2, 1)], 1), []) : Inst) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, one_job _ rfl _ _, fun t => ?_⟩, by unfold WellFormed; decide⟩
  fin_cases t
  norm_num [release, completion, speed, taskLength, toMultiprocessorScheduling]

/-- A lone continuation bit is a truncated instance encoding. -/
example (m : ℕ) : uniformMachinesReleaseMakespanDec m [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [uniformMachinesReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan
