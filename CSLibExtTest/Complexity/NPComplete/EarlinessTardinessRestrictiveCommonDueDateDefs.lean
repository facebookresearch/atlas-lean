/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit jobs, common due date `1` (restrictive, below the total `2`), and threshold `y`. -/
private abbrev twoJobs (y : ℕ) : EarlinessTardinessRestrictiveCommonDueDateInstance :=
  ([1, 1], 1, y)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : EarlinessTardinessRestrictiveCommonDueDateInstance) :
    earlinessTardinessRestrictiveCommonDueDateDec (bitEncode i) = true ↔
      WellFormed i ∧ EarlinessTardinessRestrictiveCommonDueDateFeasible i := by
  simp [earlinessTardinessRestrictiveCommonDueDateDec, bitDecode_bitEncode]

/-- Completion times `1` and `2` form a schedule with total deviation `0 + 1 = 1`. -/
private theorem twoJobs_one_feasible :
    EarlinessTardinessRestrictiveCommonDueDateFeasible (twoJobs 1) := by
  refine ⟨fun j => if j.1 = 0 then 1 else 2, ⟨fun j => ?_, fun a b hab => ?_⟩, ?_⟩
  · fin_cases j <;> simp [processingTime]
  · fin_cases a <;> fin_cases b <;> simp_all [processingTime] <;> norm_num
  · change ∑ j : Fin 2, _ ≤ _
    rw [Fin.sum_univ_two]; norm_num

/-- Total deviation `0` puts both completions at the due date `1`, where the jobs overlap. -/
private theorem twoJobs_zero_infeasible :
    ¬ EarlinessTardinessRestrictiveCommonDueDateFeasible (twoJobs 0) := by
  rintro ⟨C, ⟨-, hdis⟩, hsum⟩
  change ∑ j : Fin 2, _ ≤ _ at hsum
  rw [Fin.sum_univ_two] at hsum
  have hs : |C 0 - 1| + |C 1 - 1| ≤ 0 := by simpa using hsum
  have h0 := abs_nonneg (C 0 - 1)
  have h1 := abs_nonneg (C 1 - 1)
  have e0 : C 0 = 1 := by
    have : |C 0 - 1| = 0 := by linarith
    rwa [abs_eq_zero, sub_eq_zero] at this
  have e1 : C 1 = 1 := by
    have : |C 1 - 1| = 0 := by linarith
    rwa [abs_eq_zero, sub_eq_zero] at this
  have h := hdis 0 1 (by decide)
  simp only [e0, e1, processingTime] at h
  norm_num at h

/-- Jobs may idle: completion times `3` and `5` are a schedule, with deviation `2 + 4 = 6`. -/
example : IsSchedule (processingTime (twoJobs 6)) (fun j => if j.1 = 0 then 3 else 5) := by
  refine ⟨fun j => ?_, fun a b hab => ?_⟩
  · fin_cases j <;> simp [processingTime]
  · fin_cases a <;> fin_cases b <;> simp_all [processingTime] <;> norm_num

/-- The decision problem accepts the encoding of `twoJobs 1`. -/
example : earlinessTardinessRestrictiveCommonDueDateDec (bitEncode (twoJobs 1)) = true := by
  have hw : WellFormed (twoJobs 1) := by unfold WellFormed; decide
  simp [earlinessTardinessRestrictiveCommonDueDateDec, bitDecode_bitEncode, hw,
    twoJobs_one_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 0`. -/
example : WellFormed (twoJobs 0) ∧
    earlinessTardinessRestrictiveCommonDueDateDec (bitEncode (twoJobs 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [earlinessTardinessRestrictiveCommonDueDateDec, bitDecode_bitEncode,
    twoJobs_zero_infeasible]

/-- Malformed but feasible: a due date `1` that is not below the total `1` is not restrictive;
the job completes exactly at it, and the decision problem rejects the instance only through
`WellFormed`. -/
example : EarlinessTardinessRestrictiveCommonDueDateFeasible ([1], 1, 0) ∧
    earlinessTardinessRestrictiveCommonDueDateDec
      (bitEncode (([1], 1, 0) : EarlinessTardinessRestrictiveCommonDueDateInstance)) = false := by
  have hw : ¬ WellFormed
      (([1], 1, 0) : EarlinessTardinessRestrictiveCommonDueDateInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 1, ⟨fun j => ?_, fun a b hab => absurd (Fin.ext (by
    have ha : a.1 < 1 := a.2; have hb : b.1 < 1 := b.2; omega)) hab⟩, ?_⟩, ?_⟩
  · fin_cases j; simp [processingTime]
  · simp
  · simp [earlinessTardinessRestrictiveCommonDueDateDec, bitDecode_bitEncode, hw]

/-- Malformed: a processing time `0`. -/
example :
    ¬ WellFormed (([0, 1], 0, 5) : EarlinessTardinessRestrictiveCommonDueDateInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : earlinessTardinessRestrictiveCommonDueDateDec [true] = false := by
  have h : bitDecode (α := EarlinessTardinessRestrictiveCommonDueDateInstance) [true] = none :=
    rfl
  simp [earlinessTardinessRestrictiveCommonDueDateDec, h]

end MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate
