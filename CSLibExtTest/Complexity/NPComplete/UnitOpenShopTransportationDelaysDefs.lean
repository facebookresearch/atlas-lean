/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays

open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopTransportationDelays
  (UnitFlowShopTransportationDelaysInstance Job delay WellFormed IsUnitFlowShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UnitFlowShopTransportationDelaysInstance) :
    unitOpenShopTransportationDelaysDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopTransportationDelaysFeasible i := by
  simp [unitOpenShopTransportationDelaysDec, bitDecode_bitEncode]

/-- One job with delay `1`: machine `M₁` at `0`, then `M₂` at `2`, done by `3`. -/
private theorem delay_three_feasible : UnitOpenShopTransportationDelaysFeasible ([1], 3) :=
  ⟨fun m _ => 2 * m.1, ⟨⟨by decide, by decide, by unfold Prec; decide⟩, by decide⟩, by decide⟩

/-- The delay separates the two unit operations by `1`, so the job ends at `3` or later. -/
private theorem delay_two_infeasible :
    ¬ UnitOpenShopTransportationDelaysFeasible ([1], 2) := by
  rintro ⟨σ, ⟨-, hdel⟩, hK⟩
  have h := hdel 0
  have a := hK 0 0
  have b := hK 1 0
  change σ 0 0 + 1 + 1 ≤ σ 1 0 ∨ σ 1 0 + 1 + 1 ≤ σ 0 0 at h
  change σ 0 0 + 1 ≤ 2 at a
  change σ 1 0 + 1 ≤ 2 at b
  omega

/-- The open shop runs the operations in either order: `M₂` first is an open-shop schedule with
the delay, but not a flow-shop schedule. -/
example : IsUnitOpenShopScheduleWithDelays (n := 1) (fun _ => 1) (fun m _ => 2 * (1 - m.1)) ∧
    ¬ IsUnitFlowShopSchedule (n := 1) (fun _ => 1) (fun m _ => 2 * (1 - m.1)) :=
  ⟨⟨⟨by decide, by decide, by unfold Prec; decide⟩, by decide⟩, fun ⟨_, h⟩ => absurd (h 0)
    (by decide)⟩

/-- Two jobs without delays swap machines and finish by `2`. -/
example : UnitOpenShopTransportationDelaysFeasible ([0, 0], 2) :=
  ⟨fun m j => (m.1 + j.1) % 2, ⟨⟨by decide, by decide, by unfold Prec; decide⟩, by decide⟩,
    by decide⟩

/-- The decision problem accepts the encoding of the one job with bound `3`. -/
example : unitOpenShopTransportationDelaysDec
    (bitEncode (([1], 3) : UnitFlowShopTransportationDelaysInstance)) = true := by
  simp [unitOpenShopTransportationDelaysDec, bitDecode_bitEncode, WellFormed,
    delay_three_feasible]

/-- It rejects the encoding of the instance with bound `2`, which is well formed like every
instance. -/
example : WellFormed ([1], 2) ∧ unitOpenShopTransportationDelaysDec
    (bitEncode (([1], 2) : UnitFlowShopTransportationDelaysInstance)) = false :=
  ⟨trivial, by
    simp [unitOpenShopTransportationDelaysDec, bitDecode_bitEncode, delay_two_infeasible]⟩

/-- No instance is malformed: with no jobs the empty schedule meets even the bound `0`. -/
example : unitOpenShopTransportationDelaysDec
    (bitEncode (([], 0) : UnitFlowShopTransportationDelaysInstance)) = true := by
  have hf : UnitOpenShopTransportationDelaysFeasible ([], 0) :=
    ⟨fun _ _ => 0, ⟨⟨by decide, by decide, by unfold Prec; decide⟩, by decide⟩, by decide⟩
  simp [unitOpenShopTransportationDelaysDec, bitDecode_bitEncode, WellFormed, hf]

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopTransportationDelaysDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopTransportationDelaysInstance) [true] = none := rfl
  simp [unitOpenShopTransportationDelaysDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays
