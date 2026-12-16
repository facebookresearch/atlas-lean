/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MPMFlowShopThreeMachinesDefs

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MPMFlowShopInstance) :
    mpmFlowShopThreeMachinesDec (bitEncode i) = true ↔
      WellFormed i ∧ MPMFlowShopThreeMachinesFeasible i := by
  simp [mpmFlowShopThreeMachinesDec, bitDecode_bitEncode]

/-- One stage on machine set `μ`, the jobs' processing times, and the bound `K`. -/
private abbrev oneStage (jobs : List (List ℕ)) (K : ℕ) (μ : List ℕ) : MPMFlowShopInstance :=
  ((1, jobs, K), [μ])

/-- One job of length `2` on machine `0` completes at `2`: accepted with `K = 2`. -/
example : mpmFlowShopThreeMachinesDec (bitEncode (oneStage [[2]] 2 [0])) = true := by
  have hw : WellFormed (oneStage [[2]] 2 [0]) := by
    unfold WellFormed MPMWellFormed FlowShopScheduling.WellFormed; decide
  have hf : MPMFlowShopThreeMachinesFeasible (oneStage [[2]] 2 [0]) :=
    ⟨fun _ _ => 0, fun _ _ => 0, by
      unfold IsMPMFlowShopSchedule machineSet FlowShopScheduling.len; decide,
      by unfold FlowShopScheduling.len; decide⟩
  simp [mpmFlowShopThreeMachinesDec, bitDecode_bitEncode, hw, hf]

/-- One job of length `2` cannot complete by `1`. -/
private theorem short_infeasible : ¬ MPMFlowShopThreeMachinesFeasible (oneStage [[2]] 1 [0]) := by
  rintro ⟨σ, a, -, h⟩
  have := h ⟨0, by decide⟩ ⟨0, by decide⟩
  simp [FlowShopScheduling.len] at this

/-- The decision problem rejects the well-formed one-job instance with `K = 1`. -/
example : WellFormed (oneStage [[2]] 1 [0]) ∧
    mpmFlowShopThreeMachinesDec (bitEncode (oneStage [[2]] 1 [0])) = false :=
  ⟨by unfold WellFormed MPMWellFormed FlowShopScheduling.WellFormed; decide,
    by simp [mpmFlowShopThreeMachinesDec, bitDecode_bitEncode, short_infeasible]⟩

/-- With machine set `{0, 1}` two jobs of length `2` run side by side within `K = 2`. -/
example : MPMFlowShopThreeMachinesFeasible (oneStage [[2], [2]] 2 [0, 1]) :=
  ⟨fun _ _ => 0, fun _ j => j, by
    unfold IsMPMFlowShopSchedule machineSet FlowShopScheduling.len; decide,
    by unfold FlowShopScheduling.len; decide⟩

/-- With machine set `{0}` the two jobs share a machine and need `4 > 2` time units. -/
example : ¬ MPMFlowShopThreeMachinesFeasible (oneStage [[2], [2]] 2 [0]) := by
  rintro ⟨σ, a, ⟨hm, hd, -⟩, h⟩
  have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩
  have h1 := h ⟨0, by decide⟩ ⟨1, by decide⟩
  have m0 := hm ⟨0, by decide⟩ ⟨0, by decide⟩
  have m1 := hm ⟨0, by decide⟩ ⟨1, by decide⟩
  simp [machineSet] at m0 m1
  have := hd ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (m0.trans m1.symm)
  simp [FlowShopScheduling.len] at this h0 h1
  omega

/-- Machine `3` is outside `0, 1, 2`: malformed, although the schedule may use it. -/
example : MPMFlowShopThreeMachinesFeasible (oneStage [[2]] 2 [3]) ∧
    ¬ WellFormed (oneStage [[2]] 2 [3]) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ => 3, by
    unfold IsMPMFlowShopSchedule machineSet FlowShopScheduling.len; decide,
    by unfold FlowShopScheduling.len; decide⟩, ?_⟩
  unfold WellFormed MPMWellFormed FlowShopScheduling.WellFormed; decide

/-- One machine set per stage is required. -/
example : ¬ WellFormed (((1, [[2]], 2), [[0], [1]]) : MPMFlowShopInstance) := by
  unfold WellFormed MPMWellFormed FlowShopScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : mpmFlowShopThreeMachinesDec [true] = false := by
  have h : bitDecode (α := MPMFlowShopInstance) [true] = none := rfl
  simp [mpmFlowShopThreeMachinesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines
