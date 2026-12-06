/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance MPMWellFormed)
open MultipurposeParallelTwoMachinesMakespan (MultipurposeParallelTwoMachinesMakespanFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MPMJobShopInstance) :
    multipurposeParallelMachinesMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelTwoMachinesMakespanFeasible i := by
  simp [multipurposeParallelMachinesMakespanDec, bitDecode_bitEncode]

open MultiPurposeJobShopThreeJobs (Operation opLength IsMPMJobShopSchedule)

/-- The operation of the one-operation job `j`. -/
private abbrev op (i : MPMJobShopInstance) (j : Fin i.2.1.length)
    (h : 0 < (i.2.1.get j).length) : Operation i :=
  ⟨j, ⟨0, h⟩⟩

/-- Two unit operations that may only use machine `1` do not overlap in an MPM schedule. -/
private theorem shared_machine (i : MPMJobShopInstance) (a σ : Operation i → ℕ)
    (h : IsMPMJobShopSchedule i a σ) (t t' : Operation i) (hne : t ≠ t')
    (ht : MultiPurposeJobShopThreeJobs.eligible i t = [1])
    (ht' : MultiPurposeJobShopThreeJobs.eligible i t' = [1])
    (lt : opLength i t = 1) (lt' : opLength i t' = 1) :
    σ t + 1 ≤ σ t' ∨ σ t' + 1 ≤ σ t := by
  have ma := h.1 t
  have mb := h.1 t'
  rw [ht, List.mem_singleton] at ma
  rw [ht', List.mem_singleton] at mb
  have := h.2.1 t t' hne (ma.trans mb.symm) (by omega) (by omega)
  rwa [lt, lt'] at this

/-- `m` machines and two one-operation jobs that both need machine `1`; bound `K`. -/
private abbrev clash (m K : ℕ) : MPMJobShopInstance := (m, [[(1, [1])], [(1, [1])]], K)

/-- With deadline `2`, the jobs run one after the other on machine `1`. -/
private theorem clash_two : MultipurposeParallelTwoMachinesMakespanFeasible (clash 1 2) :=
  ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold opLength; decide⟩

/-- With deadline `1`, both jobs need machine `1` at time `0`. -/
private theorem clash_one :
    ¬ MultipurposeParallelTwoMachinesMakespanFeasible (clash 3 1) := by
  rintro ⟨a, σ, h, hK⟩
  have := shared_machine _ a σ h (op _ ⟨0, by decide⟩ (by decide)) (op _ ⟨1, by decide⟩ (by decide))
    (by decide) rfl rfl rfl rfl
  have h0 := hK (op _ ⟨0, by decide⟩ (by decide))
  have h1 := hK (op _ ⟨1, by decide⟩ (by decide))
  change σ _ + 1 ≤ 1 at h0 h1
  omega

/-- The decision problem accepts one machine with deadline `2`. -/
example : multipurposeParallelMachinesMakespanDec (bitEncode (clash 1 2)) = true := by
  have hw : WellFormed (clash 1 2) := by unfold WellFormed MPMWellFormed; decide
  simp [multipurposeParallelMachinesMakespanDec, bitDecode_bitEncode, hw, clash_two]

/-- It rejects three machines with deadline `1`: the third machine does not help, since both
jobs may only use machine `1`. -/
example : WellFormed (clash 3 1) ∧
    multipurposeParallelMachinesMakespanDec (bitEncode (clash 3 1)) = false := by
  refine ⟨by unfold WellFormed MPMWellFormed; decide, ?_⟩
  simp [multipurposeParallelMachinesMakespanDec, bitDecode_bitEncode, clash_one]

/-- Malformed: no machine, which also leaves machine `1` out of range. -/
example : ¬ WellFormed (clash 0 2) := by
  unfold WellFormed MPMWellFormed; decide

/-- Malformed: a job of two operations, though the instance is feasible. -/
example : MultipurposeParallelTwoMachinesMakespanFeasible ((2, [[(1, [1]), (1, [2])]], 2) :
      MPMJobShopInstance) ∧
    ¬ WellFormed ((2, [[(1, [1]), (1, [2])]], 2) : MPMJobShopInstance) :=
  ⟨⟨fun t => t.2 + 1, fun t => t.2, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold opLength; decide⟩, by unfold WellFormed MPMWellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelMachinesMakespanDec [true] = false := by
  have h : bitDecode (α := MPMJobShopInstance) [true] = none := rfl
  simp [multipurposeParallelMachinesMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan
