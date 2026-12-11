/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime

open MPMFlowShopThreeMachines (MPMFlowShopInstance MPMWellFormed IsMPMFlowShopSchedule machineSet)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MPMFlowShopInstance) :
    mpmFlowShopTwoMachinesMeanFlowTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ MPMFlowShopTwoMachinesMeanFlowTimeFeasible i := by
  simp [mpmFlowShopTwoMachinesMeanFlowTimeDec, bitDecode_bitEncode]

/-- One stage on machine set `μ`, the jobs' processing times, and the bound `K`. -/
private abbrev oneStage (jobs : List (List ℕ)) (K : ℕ) (μ : List ℕ) : MPMFlowShopInstance :=
  ((1, jobs, K), [μ])

/-- One job of length `2` completes at `2`: total completion time `2`, accepted with
`K = 2`. -/
example : mpmFlowShopTwoMachinesMeanFlowTimeDec (bitEncode (oneStage [[2]] 2 [0])) = true := by
  have hw : WellFormed (oneStage [[2]] 2 [0]) := by
    unfold WellFormed MPMWellFormed FlowShopScheduling.WellFormed; decide
  have hf : MPMFlowShopTwoMachinesMeanFlowTimeFeasible (oneStage [[2]] 2 [0]) :=
    ⟨fun _ _ => 0, fun _ _ => 0, by
      unfold IsMPMFlowShopSchedule machineSet FlowShopScheduling.len; decide, by decide,
      by unfold FlowShopScheduling.len; decide⟩
  simp [mpmFlowShopTwoMachinesMeanFlowTimeDec, bitDecode_bitEncode, hw, hf]

/-- One job of length `2` completes at `2` at the earliest, above `K = 1`. -/
private theorem short_infeasible :
    ¬ MPMFlowShopTwoMachinesMeanFlowTimeFeasible (oneStage [[2]] 1 [0]) := by
  rintro ⟨σ, a, -, -, h⟩
  have := h ⟨0, by decide⟩ rfl
  simp [FlowShopScheduling.len] at this

/-- The decision problem rejects the well-formed one-job instance with `K = 1`. -/
example : WellFormed (oneStage [[2]] 1 [0]) ∧
    mpmFlowShopTwoMachinesMeanFlowTimeDec (bitEncode (oneStage [[2]] 1 [0])) = false :=
  ⟨by unfold WellFormed MPMWellFormed FlowShopScheduling.WellFormed; decide,
    by simp [mpmFlowShopTwoMachinesMeanFlowTimeDec, bitDecode_bitEncode, short_infeasible]⟩

/-- Two jobs of length `0` on machine `0` may not start together, although they would not
overlap: the start-time clause makes total completion time `0` infeasible. -/
example : IsMPMFlowShopSchedule (oneStage [[0], [0]] 0 [0]) (fun _ _ => 0) (fun _ _ => 0) ∧
    ¬ MPMFlowShopTwoMachinesMeanFlowTimeFeasible (oneStage [[0], [0]] 0 [0]) := by
  refine ⟨by unfold IsMPMFlowShopSchedule machineSet FlowShopScheduling.len; decide, ?_⟩
  rintro ⟨σ, a, ⟨hm, -, -⟩, hne, h⟩
  have hs := h ⟨0, by decide⟩ rfl
  have m0 := hm ⟨0, by decide⟩ ⟨0, by decide⟩
  have m1 := hm ⟨0, by decide⟩ ⟨1, by decide⟩
  simp [machineSet] at m0 m1
  have := hne ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (m0.trans m1.symm)
  simp [Fin.sum_univ_two, FlowShopScheduling.len] at hs this
  omega

/-- With machine set `{0, 1}` two jobs of length `1` complete at `1` each: total `2`. -/
example : MPMFlowShopTwoMachinesMeanFlowTimeFeasible (oneStage [[1], [1]] 2 [0, 1]) :=
  ⟨fun _ _ => 0, fun _ j => j, by
    unfold IsMPMFlowShopSchedule machineSet FlowShopScheduling.len; decide, by decide,
    by unfold FlowShopScheduling.len; decide⟩

/-- Machine `2` is outside `0, 1`: malformed, although the schedule may use it. -/
example : MPMFlowShopTwoMachinesMeanFlowTimeFeasible (oneStage [[2]] 2 [2]) ∧
    ¬ WellFormed (oneStage [[2]] 2 [2]) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ => 2, by
    unfold IsMPMFlowShopSchedule machineSet FlowShopScheduling.len; decide, by decide,
    by unfold FlowShopScheduling.len; decide⟩, ?_⟩
  unfold WellFormed MPMWellFormed FlowShopScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : mpmFlowShopTwoMachinesMeanFlowTimeDec [true] = false := by
  have h : bitDecode (α := MPMFlowShopInstance) [true] = none := rfl
  simp [mpmFlowShopTwoMachinesMeanFlowTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime
