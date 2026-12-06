/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs

open JobShopFixedJobsWeightedTardiness (JobShopFixedJobsWeightedTardinessInstance dueDate weight
  IsSchedule releaseDate)
open JobShopScheduling (taskLength)
open MultipurposeFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : JobShopFixedJobsWeightedTardinessInstance) :
    jobShopFixedJobsWeightedLateJobsDec k (bitEncode i) = true ↔
      JobShopFixedJobsWeightedTardiness.WellFormed k i ∧
        JobShopFixedJobsWeightedLateJobsFeasible i := by
  simp [jobShopFixedJobsWeightedLateJobsDec, bitDecode_bitEncode]

/-- One job with one operation of length `2` on machine `1`, released at `r`, due at `d`, of
weight `1`, with bound `K`. -/
private abbrev one (r d K : ℕ) : JobShopFixedJobsWeightedTardinessInstance :=
  ((1, [[(2, 1)]], K), [(r, d, 1)], [])

/-- The one-job instance is well formed for one job. -/
private theorem one_wellFormed (r d K : ℕ) :
    JobShopFixedJobsWeightedTardiness.WellFormed 1 (one r d K) :=
  ⟨rfl, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, rfl, by dsimp only; decide,
    { irrefl := fun a h => by simp [Prec] at h, trans := fun a b c h => by simp [Prec] at h }⟩

/-- Starting at `r` and completing at `r + 2` is a schedule of the one-job instance. -/
private theorem one_schedule (r d K : ℕ) :
    IsSchedule (one r d K) (fun _ => r) (fun _ => r + 2) := by
  refine ⟨fun t t' _ _ => ?_, fun t t' _ h => absurd h (lt_irrefl _), fun j l l' h => ?_,
    fun j l _ => by simp [releaseDate], fun j l _ => by simp [taskLength], fun a b h => by
      simp [Prec] at h⟩
  · obtain ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ := t
    obtain ⟨⟨j', hj'⟩, ⟨l', hl'⟩⟩ := t'
    change j < 1 at hj; change j' < 1 at hj'
    obtain rfl : j = 0 := by omega
    obtain rfl : j' = 0 := by omega
    change l < 1 at hl; change l' < 1 at hl'
    obtain rfl : l = 0 := by omega
    obtain rfl : l' = 0 := by omega
    rfl
  · obtain ⟨j, hj⟩ := j
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    have := l'.2
    change (l' : ℕ) < 1 at this
    omega

/-- The job completes at its due date `2`, so no job is late: accepted with `K = 0`. -/
example : jobShopFixedJobsWeightedLateJobsDec 1 (bitEncode (one 0 2 0)) = true := by
  have hf : JobShopFixedJobsWeightedLateJobsFeasible (one 0 2 0) :=
    ⟨_, _, one_schedule 0 2 0, by simp [dueDate]⟩
  simp [jobShopFixedJobsWeightedLateJobsDec, bitDecode_bitEncode, one_wellFormed, hf]

/-- Released at `0`, the job completes at `2` at the earliest, after its due date `1`: late
weight `1 > 0`. -/
private theorem one_late : ¬ JobShopFixedJobsWeightedLateJobsFeasible (one 0 1 0) := by
  rintro ⟨σ, C, hS, hc⟩
  have hC := hS.2.2.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  simp [taskLength] at hC
  have hlate : dueDate (one 0 1 0) ⟨0, by decide⟩ < C ⟨0, by decide⟩ := by
    simp [dueDate]; omega
  have hs := (Finset.single_le_sum (f := fun j => weight (one 0 1 0) j)
    (s := Finset.univ.filter fun j => dueDate (one 0 1 0) j < C j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ
      (⟨0, by decide⟩ : JobShopFixedJobsWeightedTardiness.Job (one 0 1 0)), hlate⟩)).trans hc
  simp [weight] at hs

/-- The decision problem rejects the well-formed one-job instance due at `1` with `K = 0`. -/
example : JobShopFixedJobsWeightedTardiness.WellFormed 1 (one 0 1 0) ∧
    jobShopFixedJobsWeightedLateJobsDec 1 (bitEncode (one 0 1 0)) = false :=
  ⟨one_wellFormed 0 1 0,
    by simp [jobShopFixedJobsWeightedLateJobsDec, bitDecode_bitEncode, one_late]⟩

/-- The bound `K = 1` covers the late job of weight `1`. -/
example : JobShopFixedJobsWeightedLateJobsFeasible (one 0 1 1) :=
  ⟨_, _, one_schedule 0 1 1, by simp [dueDate, weight]⟩

/-- The number of jobs is fixed: the one-job instance is malformed for `k = 2`. -/
example : ¬ JobShopFixedJobsWeightedTardiness.WellFormed 2 (one 0 2 0) := fun h =>
  absurd h.1 (by decide)

/-- A missing triple reads as `(0, 0, 0)`: the job is late but of weight `0`, so the empty
triple list is feasible; one triple per job is required. -/
example : JobShopFixedJobsWeightedLateJobsFeasible ((1, [[(2, 1)]], 0), [], []) ∧
    ¬ JobShopFixedJobsWeightedTardiness.WellFormed 1
      (((1, [[(2, 1)]], 0), [], []) : JobShopFixedJobsWeightedTardinessInstance) := by
  refine ⟨⟨fun _ => 0, fun _ => 2, ?_, by simp [weight]⟩,
    fun h => absurd h.2.2.2.2.2.1 (by decide)⟩
  have := one_schedule 0 0 0
  exact ⟨this.1, this.2.1, this.2.2.1, fun j l _ => by simp [releaseDate], this.2.2.2.2.1,
    fun a b h => by simp [Prec] at h⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example (k : ℕ) : jobShopFixedJobsWeightedLateJobsDec k [true] = false := by
  have h : bitDecode (α := JobShopFixedJobsWeightedTardinessInstance) [true] = none := rfl
  simp [jobShopFixedJobsWeightedLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs
