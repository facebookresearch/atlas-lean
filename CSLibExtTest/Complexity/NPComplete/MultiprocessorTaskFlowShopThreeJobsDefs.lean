/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs

open MultipurposeFlowShopThreeJobs
  (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTFlowShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MultipurposeFlowShopThreeJobsInstance) :
    multiprocessorTaskFlowShopThreeJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskFlowShopThreeJobsFeasible i := by
  simp [multiprocessorTaskFlowShopThreeJobsDec, bitDecode_bitEncode]

/-- A job completes no earlier than the end of any of its operations. -/
private theorem le_completion {n r : ℕ} (p σ : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    σ j s + p j s ≤ completionTime p σ j :=
  Finset.le_sup (f := fun s => σ j s + p j s) (Finset.mem_univ s)

/-- Three unit jobs on one stage with processor set `μ`, bound `K`. -/
private abbrev three (μ : List ℕ) (K : ℕ) : MultipurposeFlowShopThreeJobsInstance :=
  (1, [μ], [[1], [1], [1]], K)

/-- On processor `0` the three jobs run at `0, 1, 2` and finish by `3`: accepted. -/
example : multiprocessorTaskFlowShopThreeJobsDec (bitEncode (three [0] 3)) = true := by
  have hw : WellFormed (three [0] 3) :=
    ⟨⟨by unfold StagesWellFormed; decide, rfl, by decide⟩, by decide⟩
  have hf : MultiprocessorTaskFlowShopThreeJobsFeasible (three [0] 3) := by
    refine ⟨![![0], ![1], ![2]], ⟨by decide, fun i s i' s' hne _ => ?_⟩,
      by unfold completionTime processingTime; decide⟩
    fin_cases i <;> fin_cases s <;> fin_cases i' <;> fin_cases s' <;>
      first | exact absurd rfl hne | decide
  simp [multiprocessorTaskFlowShopThreeJobsDec, bitDecode_bitEncode, hw, hf]

/-- Three unit jobs sharing processor `0` need three time units, more than `K = 2`. -/
private theorem shared_infeasible :
    ¬ MultiprocessorTaskFlowShopThreeJobsFeasible (three [0] 2) := by
  rintro ⟨σ, ⟨-, hdis⟩, h⟩
  have c0 := (le_completion _ σ ⟨0, by decide⟩ ⟨0, by decide⟩).trans (h ⟨0, by decide⟩)
  have c1 := (le_completion _ σ ⟨1, by decide⟩ ⟨0, by decide⟩).trans (h ⟨1, by decide⟩)
  have c2 := (le_completion _ σ ⟨2, by decide⟩ ⟨0, by decide⟩).trans (h ⟨2, by decide⟩)
  have d01 := hdis ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    ⟨0, by simp, by simp⟩
  have d02 := hdis ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
    ⟨0, by simp, by simp⟩
  have d12 := hdis ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
    ⟨0, by simp, by simp⟩
  simp [processingTime] at c0 c1 c2 d01 d02 d12
  omega

/-- The decision problem rejects the well-formed shared instance with `K = 2`. -/
example : WellFormed (three [0] 2) ∧
    multiprocessorTaskFlowShopThreeJobsDec (bitEncode (three [0] 2)) = false :=
  ⟨⟨⟨by unfold StagesWellFormed; decide, rfl, by decide⟩, by decide⟩,
    by simp [multiprocessorTaskFlowShopThreeJobsDec, bitDecode_bitEncode, shared_infeasible]⟩

/-- A stage with no processor is malformed here, although its operations then clash with
nothing and all finish by `1`; the parent `FMPM|n = 3|C_max` instance is well formed. -/
example : MultipurposeFlowShopThreeJobs.WellFormed (three [] 1) ∧
    MultiprocessorTaskFlowShopThreeJobsFeasible (three [] 1) ∧ ¬ WellFormed (three [] 1) := by
  refine ⟨⟨by unfold StagesWellFormed; decide, rfl, by decide⟩,
    ⟨fun _ _ => 0, ⟨by decide, fun i s i' s' hne hk => ?_⟩,
      by unfold completionTime processingTime; decide⟩, fun h => absurd h.2 (by decide)⟩
  simp at hk

/-- Exactly three jobs are required. -/
example : ¬ WellFormed ((1, [[0]], [[1], [1]], 3) : MultipurposeFlowShopThreeJobsInstance) :=
  fun h => absurd h.1.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskFlowShopThreeJobsDec [true] = false := by
  have h : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) [true] = none := rfl
  simp [multiprocessorTaskFlowShopThreeJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs
