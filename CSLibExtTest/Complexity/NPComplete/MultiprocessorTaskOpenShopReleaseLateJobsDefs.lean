/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (UnitJobs)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MultiprocessorTaskOpenShopReleaseLateJobsInstance) :
    multiprocessorTaskOpenShopReleaseLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskOpenShopReleaseLateJobsFeasible i := by
  simp [multiprocessorTaskOpenShopReleaseLateJobsDec, bitDecode_bitEncode]

/-- One unit job on machine `0`, released at `r` and due at `d`; bound `K`. -/
private abbrev one (r d K : ℕ) : MultiprocessorTaskOpenShopReleaseLateJobsInstance :=
  (1, [[0]], [([1], (r, d))], K)

/-- The one-job instance is well formed. -/
private theorem one_wellFormed (r d K : ℕ) : WellFormed (one r d K) :=
  ⟨by unfold StagesWellFormed; dsimp only; decide, by unfold UnitJobs; simp⟩

/-- Starting the job at `r` is an open-shop schedule. -/
private theorem one_schedule (r d K : ℕ) :
    IsMPTOpenShopSchedule (n := (one r d K).2.2.1.length) (one r d K).2.1 (fun _ _ => 1)
      (fun _ _ => r) := by
  refine ⟨fun i s s' hne => ?_, fun i s i' s' hne _ => ?_⟩
  · fin_cases i; fin_cases s; fin_cases s'
    exact absurd rfl hne
  · fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
    exact absurd rfl hne

/-- Released at `0`, the job completes at `1`, its due date: accepted with `K = 0`. -/
example : multiprocessorTaskOpenShopReleaseLateJobsDec (bitEncode (one 0 1 0)) = true := by
  have hf : MultiprocessorTaskOpenShopReleaseLateJobsFeasible (one 0 1 0) :=
    ⟨fun _ _ => 0, one_schedule 0 1 0, fun j s => by simp [releaseDate],
      by unfold dueDate completionTime; decide⟩
  simp [multiprocessorTaskOpenShopReleaseLateJobsDec, bitDecode_bitEncode, one_wellFormed, hf]

/-- Released at `1`, the job completes at `2` at the earliest, after its due date `1`. -/
private theorem released_late :
    ¬ MultiprocessorTaskOpenShopReleaseLateJobsFeasible (one 1 1 0) := by
  rintro ⟨σ, -, hr, hc⟩
  have h0 := hr ⟨0, by decide⟩ ⟨0, by decide⟩
  have c0 := Finset.le_sup (f := fun s => σ ⟨0, by decide⟩ s + 1)
    (Finset.mem_univ (⟨0, by decide⟩ : Fin 1))
  have hl := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))
    (Finset.mem_univ ⟨0, by decide⟩)
  simp [releaseDate, dueDate, completionTime] at h0 c0 hl
  omega

/-- The decision problem rejects the well-formed instance released at `1` and due at `1`. -/
example : WellFormed (one 1 1 0) ∧
    multiprocessorTaskOpenShopReleaseLateJobsDec (bitEncode (one 1 1 0)) = false :=
  ⟨one_wellFormed 1 1 0,
    by simp [multiprocessorTaskOpenShopReleaseLateJobsDec, bitDecode_bitEncode, released_late]⟩

/-- The bound `K = 1` allows the late job. -/
example : MultiprocessorTaskOpenShopReleaseLateJobsFeasible (one 1 1 1) :=
  ⟨fun _ _ => 1, one_schedule 1 1 1, fun j s => by simp [releaseDate],
    by unfold dueDate completionTime; decide⟩

/-- Processing time `2` is malformed: the schedule counts every operation as unit time. -/
example : MultiprocessorTaskOpenShopReleaseLateJobsFeasible (1, [[0]], [([2], (0, 1))], 0) ∧
    ¬ WellFormed ((1, [[0]], [([2], (0, 1))], 0) :
      MultiprocessorTaskOpenShopReleaseLateJobsInstance) := by
  refine ⟨⟨fun _ _ => 0, ?_, fun j s => by simp [releaseDate],
    by unfold dueDate completionTime; decide⟩, fun h => absurd h.2 (by unfold UnitJobs; decide)⟩
  exact one_schedule 0 1 0

/-- A machine index outside `0, …, m - 1` is malformed. -/
example : ¬ WellFormed ((1, [[1]], [([1], (0, 1))], 0) :
    MultiprocessorTaskOpenShopReleaseLateJobsInstance) := fun h =>
  absurd h.1 (by unfold StagesWellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskOpenShopReleaseLateJobsDec [true] = false := by
  have h : bitDecode (α := MultiprocessorTaskOpenShopReleaseLateJobsInstance) [true] = none := rfl
  simp [multiprocessorTaskOpenShopReleaseLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs
