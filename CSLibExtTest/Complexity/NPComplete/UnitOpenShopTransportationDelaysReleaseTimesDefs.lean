/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes

open UnitOpenShopTransportationDelays (IsUnitOpenShopScheduleWithDelays)
open UnitFlowShopTransportationDelaysReleaseTimes
  (UnitFlowShopTransportationDelaysReleaseTimesInstance Job releaseDate delay WellFormed)
open UnitFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UnitFlowShopTransportationDelaysReleaseTimesInstance) :
    unitOpenShopTransportationDelaysReleaseTimesDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopTransportationDelaysReleaseTimesFeasible i := by
  simp [unitOpenShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode]

/-- The accessors read the release date and the delay of a job. -/
example : releaseDate ([(3, 4)], 0) ⟨0, by decide⟩ = 3 ∧
    delay ([(3, 4)], 0) ⟨0, by decide⟩ = 4 := ⟨rfl, rfl⟩

/-- One job released at `0` with delay `1`: operations at `0` and `2`, completion `3`. -/
private theorem one_three_feasible :
    UnitOpenShopTransportationDelaysReleaseTimesFeasible ([(0, 1)], 3) :=
  ⟨fun m _ => 2 * m.1, ⟨⟨by decide, by decide, by unfold Prec; decide⟩, by decide⟩, by decide,
    by decide⟩

/-- The delay puts the later operation at `2` or later, so the completion is at least `3`. -/
private theorem one_two_infeasible :
    ¬ UnitOpenShopTransportationDelaysReleaseTimesFeasible ([(0, 1)], 2) := by
  rintro ⟨σ, ⟨-, hdel⟩, -, hsum⟩
  have h := hdel 0
  change σ 0 0 + 1 + 1 ≤ σ 1 0 ∨ σ 1 0 + 1 + 1 ≤ σ 0 0 at h
  change ∑ j : Fin 1, (max (σ 0 j) (σ 1 j) + 1) ≤ 2 at hsum
  rw [Fin.sum_univ_one] at hsum
  omega

/-- Both operations wait for the release date: released at `2` without delay, the job completes
at `4` or later. -/
example : ¬ UnitOpenShopTransportationDelaysReleaseTimesFeasible ([(2, 0)], 3) := by
  rintro ⟨σ, ⟨⟨-, hjob, -⟩, -⟩, hr, hsum⟩
  have a := hr 0 0
  have b := hr 1 0
  change 2 ≤ σ 0 0 at a
  change 2 ≤ σ 1 0 at b
  have hne : σ 0 0 ≠ σ 1 0 := fun h => absurd (hjob 0 h) (by decide)
  change ∑ j : Fin 1, (max (σ 0 j) (σ 1 j) + 1) ≤ 3 at hsum
  rw [Fin.sum_univ_one] at hsum
  omega

/-- The decision problem accepts the encoding of the one job with bound `3`. -/
example : unitOpenShopTransportationDelaysReleaseTimesDec
    (bitEncode (([(0, 1)], 3) : UnitFlowShopTransportationDelaysReleaseTimesInstance)) =
      true := by
  simp [unitOpenShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode, WellFormed,
    one_three_feasible]

/-- It rejects the encoding of the instance with bound `2`, which is well formed like every
instance. -/
example : WellFormed ([(0, 1)], 2) ∧ unitOpenShopTransportationDelaysReleaseTimesDec
    (bitEncode (([(0, 1)], 2) : UnitFlowShopTransportationDelaysReleaseTimesInstance)) = false :=
  ⟨trivial, by
    simp [unitOpenShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode,
      one_two_infeasible]⟩

/-- No instance is malformed: with no jobs the empty schedule meets even the bound `0`. -/
example : unitOpenShopTransportationDelaysReleaseTimesDec
    (bitEncode (([], 0) : UnitFlowShopTransportationDelaysReleaseTimesInstance)) = true := by
  have hf : UnitOpenShopTransportationDelaysReleaseTimesFeasible ([], 0) :=
    ⟨fun _ _ => 0, ⟨⟨by decide, by decide, by unfold Prec; decide⟩, by decide⟩, by decide,
      by decide⟩
  simp [unitOpenShopTransportationDelaysReleaseTimesDec, bitDecode_bitEncode, WellFormed, hf]

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopTransportationDelaysReleaseTimesDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopTransportationDelaysReleaseTimesInstance) [true] = none :=
    rfl
  simp [unitOpenShopTransportationDelaysReleaseTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes
