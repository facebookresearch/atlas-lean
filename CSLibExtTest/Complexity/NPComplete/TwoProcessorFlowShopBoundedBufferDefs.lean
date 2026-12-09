/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBufferDefs
import Mathlib.Order.Interval.Set.Disjoint

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two jobs with unit tasks on both processors, deadline `D` and buffer bound `0`. -/
private abbrev twoJobs (D : ℕ) : TwoProcessorFlowShopBoundedBufferInstance :=
  ([(1, 1), (1, 1)], D, 0)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorFlowShopBoundedBufferInstance) :
    twoProcessorFlowShopBoundedBufferDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorFlowShopBoundedBufferFeasible i := by
  simp [twoProcessorFlowShopBoundedBufferDec, bitDecode_bitEncode]

/-- Job `j` runs on processor 1 at time `j` and on processor 2 at time `j + 1`, so no job ever
waits and the buffer stays empty. -/
private theorem twoJobs_three_feasible :
    TwoProcessorFlowShopBoundedBufferFeasible (twoJobs 3) := by
  have hl : ∀ j : Fin 2, (([(1, 1), (1, 1)] : List (ℕ × ℕ)).get j).1 = 1 := by decide
  refine ⟨fun j => j.1, fun j => j.1 + 1, ⟨by decide, by decide, by decide, by decide, ?_,
    by decide, by decide⟩, fun u => ?_⟩
  · intro j
    rw [Set.Ico_disjoint_Ico]
    revert j
    decide
  · rw [Finset.filter_false_of_mem fun j _ => by have := hl j; dsimp only; omega]
    simp

/-- With deadline `1` a job cannot finish on processor 1 and then run on processor 2. -/
private theorem twoJobs_one_infeasible :
    ¬ TwoProcessorFlowShopBoundedBufferFeasible (twoJobs 1) := by
  rintro ⟨σ₁, σ₂, ⟨-, -, -, -, -, hD, hflow⟩, -⟩
  have h₁ := hflow ⟨0, by decide⟩
  have h₂ := (hD ⟨0, by decide⟩).2
  change σ₁ _ + 1 ≤ σ₂ _ at h₁
  change σ₂ _ + 1 ≤ 1 at h₂
  omega

/-- The buffer counts a job that has left processor 1 and waits for processor 2: in the schedule
where job `0` takes processor 2 for two units, job `1` waits at time `2`. -/
example :
    (Finset.univ.filter fun j : Fin 2 =>
      (fun j : Fin 2 => j.1) j + (([(1, 2), (1, 1)] : List (ℕ × ℕ)).get j).1 ≤ 2 ∧
        2 < (fun j : Fin 2 => if j.1 = 0 then 1 else 3) j).card = 1 := by
  decide

/-- The decision problem accepts the encoding of `twoJobs 3`. -/
example : twoProcessorFlowShopBoundedBufferDec (bitEncode (twoJobs 3)) = true := by
  have hw : WellFormed (twoJobs 3) := by unfold WellFormed; decide
  simp [twoProcessorFlowShopBoundedBufferDec, bitDecode_bitEncode, hw, twoJobs_three_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 1`. -/
example : WellFormed (twoJobs 1) ∧
    twoProcessorFlowShopBoundedBufferDec (bitEncode (twoJobs 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoProcessorFlowShopBoundedBufferDec, bitDecode_bitEncode, twoJobs_one_infeasible]

/-- Malformed but feasible: deadline `0` with no jobs is met vacuously, and the decision problem
rejects it only through `WellFormed`. -/
example : TwoProcessorFlowShopBoundedBufferFeasible ([], 0, 0) ∧
    twoProcessorFlowShopBoundedBufferDec
      (bitEncode (([], 0, 0) : TwoProcessorFlowShopBoundedBufferInstance)) = false := by
  have hw : ¬ WellFormed (([], 0, 0) : TwoProcessorFlowShopBoundedBufferInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, ⟨by decide, by decide, by decide, by decide,
    fun j => j.elim0, by decide, by decide⟩, fun _ => by simp⟩, ?_⟩
  simp [twoProcessorFlowShopBoundedBufferDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorFlowShopBoundedBufferDec [true] = false := by
  have h : bitDecode (α := TwoProcessorFlowShopBoundedBufferInstance) [true] = none := rfl
  simp [twoProcessorFlowShopBoundedBufferDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer
