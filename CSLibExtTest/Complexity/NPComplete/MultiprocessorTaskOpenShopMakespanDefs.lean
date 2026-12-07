/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespanDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage
  processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open MultiprocessorTaskOpenShopThreeMachines (MultiprocessorTaskOpenShopThreeMachinesFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MultipurposeFlowShopThreeJobsInstance) :
    multiprocessorTaskOpenShopMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskOpenShopThreeMachinesFeasible i := by
  simp [multiprocessorTaskOpenShopMakespanDec, bitDecode_bitEncode]

/-- A job completes no earlier than the end of any of its operations. -/
private theorem le_completion {n r : ℕ} (p σ : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    σ j s + p j s ≤ completionTime p σ j :=
  Finset.le_sup (f := fun s => σ j s + p j s) (Finset.mem_univ s)

/-- `processingTime` reads the listed times; a missing time reads as `0`. -/
example : processingTime ((3, [[0], [1]], [[2]], 2) : MultipurposeFlowShopThreeJobsInstance)
      ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 ∧
    processingTime ((3, [[0], [1]], [[2]], 2) : MultipurposeFlowShopThreeJobsInstance)
      ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := ⟨rfl, rfl⟩

/-- One job of length `2` on processor `0` completes at `2`: accepted with `K = 2`. -/
example : multiprocessorTaskOpenShopMakespanDec
    (bitEncode ((3, [[0]], [[2]], 2) : MultipurposeFlowShopThreeJobsInstance)) = true := by
  have hw : WellFormed ((3, [[0]], [[2]], 2) : MultipurposeFlowShopThreeJobsInstance) :=
    ⟨by decide, by unfold StagesWellFormed; decide, by decide⟩
  have hf : MultiprocessorTaskOpenShopThreeMachinesFeasible (3, [[0]], [[2]], 2) := by
    refine ⟨fun _ _ => 0, ⟨fun i s s' hne => ?_, fun i s i' s' hne _ => ?_⟩,
      by unfold completionTime processingTime; decide⟩
    · fin_cases i; fin_cases s; fin_cases s'
      exact absurd rfl hne
    · fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
      exact absurd rfl hne
  simp [multiprocessorTaskOpenShopMakespanDec, bitDecode_bitEncode, hw, hf]

/-- The two unit operations of one job may not overlap, even on different processors, so they
need `2 > 1` time units. -/
private theorem twoOps_infeasible :
    ¬ MultiprocessorTaskOpenShopThreeMachinesFeasible (3, [[0], [1]], [[1, 1]], 1) := by
  rintro ⟨σ, ⟨hjob, -⟩, h⟩
  have c0 := (le_completion _ σ ⟨0, by decide⟩ ⟨0, by decide⟩).trans (h ⟨0, by decide⟩)
  have c1 := (le_completion _ σ ⟨0, by decide⟩ ⟨1, by decide⟩).trans (h ⟨0, by decide⟩)
  have hd := hjob ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  simp [processingTime] at c0 c1 hd
  omega

/-- The decision problem rejects the well-formed two-operation job with `K = 1`. -/
example : WellFormed ((3, [[0], [1]], [[1, 1]], 1) : MultipurposeFlowShopThreeJobsInstance) ∧
    multiprocessorTaskOpenShopMakespanDec
      (bitEncode ((3, [[0], [1]], [[1, 1]], 1) : MultipurposeFlowShopThreeJobsInstance)) =
        false :=
  ⟨⟨by decide, by unfold StagesWellFormed; decide, by decide⟩,
    by simp [multiprocessorTaskOpenShopMakespanDec, bitDecode_bitEncode,
      twoOps_infeasible]⟩

/-- Any positive number of processors is allowed: two processors are well formed here. -/
example : WellFormed ((2, [[0]], [[2]], 2) : MultipurposeFlowShopThreeJobsInstance) :=
  ⟨by decide, by unfold StagesWellFormed; decide, by decide⟩

/-- No processor is malformed, although a stage with no processor clashes with nothing. -/
example : MultiprocessorTaskOpenShopThreeMachinesFeasible (0, [[]], [[2]], 2) ∧
    ¬ WellFormed ((0, [[]], [[2]], 2) : MultipurposeFlowShopThreeJobsInstance) := by
  refine ⟨⟨fun _ _ => 0, ⟨fun i s s' hne => ?_, fun i s i' s' hne _ => ?_⟩,
    by unfold completionTime processingTime; decide⟩, fun h => absurd h.1 (by decide)⟩
  · fin_cases i; fin_cases s; fin_cases s'
    exact absurd rfl hne
  · fin_cases i; fin_cases s; fin_cases i'; fin_cases s'
    exact absurd rfl hne

/-- A job listing more times than there are stages is malformed. -/
example : ¬ WellFormed ((3, [[0]], [[2, 5]], 2) : MultipurposeFlowShopThreeJobsInstance) :=
  fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskOpenShopMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) [true] = none := rfl
  simp [multiprocessorTaskOpenShopMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespan
