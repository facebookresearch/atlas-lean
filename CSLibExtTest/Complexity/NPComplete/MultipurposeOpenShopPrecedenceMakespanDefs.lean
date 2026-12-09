/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan

open MultipurposeFlowShopPrecedenceMakespan (MultipurposeFlowShopPrecedenceMakespanInstance
  WellFormed Job Stage Prec completionTime)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeFlowShopPrecedenceMakespanInstance) :
    multipurposeOpenShopPrecedenceMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeOpenShopPrecedenceMakespanFeasible i := by
  simp [multipurposeOpenShopPrecedenceMakespanDec, bitDecode_bitEncode]

/-- The single pair `0 → 1` is a strict order. -/
private theorem strictOrder_arc (n : ℕ) : IsStrictOrder (Fin n) (Prec [(0, 1)]) where
  irrefl a h := by simp [Prec] at h; omega
  trans a b c h h' := by simp [Prec] at h h'; omega

/-- Two unit jobs `0 → 1` on one machine, one stage, and the bound `K`. -/
private abbrev chain (K : ℕ) : MultipurposeFlowShopPrecedenceMakespanInstance :=
  (1, [[0]], [[1], [1]], [(0, 1)], K)

/-- `chain K` is well formed. -/
private theorem chain_wellFormed (K : ℕ) : WellFormed (chain K) := by
  refine ⟨?_, ?_, ?_, ⟨?_, strictOrder_arc 2⟩⟩ <;>
    dsimp only [chain, MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed] <;> decide

/-- Job `0` at time `0`, job `1` at time `1`: makespan `2`. -/
private theorem chain_two_feasible : MultipurposeOpenShopPrecedenceMakespanFeasible (chain 2) :=
  ⟨fun j _ => j, fun _ _ => 0, by
    unfold IsMPMOpenShopPrecedenceSchedule IsMPMOpenShopSchedule completionTime Prec; decide, by
    unfold completionTime; decide⟩

/-- Job `1` cannot start before job `0` completes, so it completes at `2` or later. -/
private theorem chain_one_infeasible :
    ¬ MultipurposeOpenShopPrecedenceMakespanFeasible (chain 1) := by
  rintro ⟨σ, a, ⟨-, hprec⟩, hK⟩
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have c1 : σ 1 0 + 1 ≤ completionTime (fun _ _ => 1) σ 1 :=
    Finset.le_sup (f := fun s => σ 1 s + 1) (Finset.mem_univ 0)
  have hp := hprec 0 1 (by simp [Prec]) 0
  have k1 : completionTime (fun _ _ => 1) σ 1 ≤ 1 := hK 1
  omega

/-- The decision problem accepts the encoding of `chain 2`. -/
example : multipurposeOpenShopPrecedenceMakespanDec (bitEncode (chain 2)) = true := by
  simp [multipurposeOpenShopPrecedenceMakespanDec, bitDecode_bitEncode, chain_wellFormed,
    chain_two_feasible]

/-- It rejects the encoding of the well-formed instance `chain 1`. -/
example : WellFormed (chain 1) ∧
    multipurposeOpenShopPrecedenceMakespanDec (bitEncode (chain 1)) = false :=
  ⟨chain_wellFormed 1, by
    simp [multipurposeOpenShopPrecedenceMakespanDec, bitDecode_bitEncode, chain_one_infeasible]⟩

/-- In an open shop the stages of a job run in any order: stage `1` before stage `0` is
accepted, unlike in a flow shop. -/
example : IsMPMOpenShopSchedule (n := 1) 2 [[0], [1]] (fun _ _ => 1) (fun _ s => 1 - s)
      (fun _ s => s) ∧
    ¬ MultipurposeFlowShopPrecedenceMakespan.IsMPMFlowShopSchedule (n := 1) 2 [[0], [1]]
      (fun _ _ => 1) (fun _ s => 1 - s) (fun _ s => s) := by
  unfold IsMPMOpenShopSchedule MultipurposeFlowShopPrecedenceMakespan.IsMPMFlowShopSchedule
  decide

/-- The operations of one job may not overlap, even on different machines. -/
example : ¬ IsMPMOpenShopSchedule (n := 1) 2 [[0], [1]] (fun _ _ => 1) (fun _ _ => 0)
    (fun _ s => s) := by
  unfold IsMPMOpenShopSchedule; decide

/-- Malformed: a processing time `2`. The feasibility predicate uses unit times and accepts the
instance; `WellFormed` rejects it. -/
example : MultipurposeOpenShopPrecedenceMakespanFeasible (1, [[0]], [[2], [1]], [(0, 1)], 2) ∧
    ¬ WellFormed ((1, [[0]], [[2], [1]], [(0, 1)], 2) :
      MultipurposeFlowShopPrecedenceMakespanInstance) ∧
    multipurposeOpenShopPrecedenceMakespanDec (bitEncode ((1, [[0]], [[2], [1]], [(0, 1)], 2) :
      MultipurposeFlowShopPrecedenceMakespanInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0]], [[2], [1]], [(0, 1)], 2) :
      MultipurposeFlowShopPrecedenceMakespanInstance) := fun h => absurd h.2.2.1 (by decide)
  refine ⟨chain_two_feasible, hw, ?_⟩
  simp [multipurposeOpenShopPrecedenceMakespanDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeOpenShopPrecedenceMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeFlowShopPrecedenceMakespanInstance) [true] = none := rfl
  simp [multipurposeOpenShopPrecedenceMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan
