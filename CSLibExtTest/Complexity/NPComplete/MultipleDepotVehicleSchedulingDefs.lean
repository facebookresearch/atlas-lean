/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MultipleDepotVehicleSchedulingInstance) :
    multipleDepotVehicleSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipleDepotVehicleSchedulingFeasible i := by
  simp [multipleDepotVehicleSchedulingDec, bitDecode_bitEncode]

/-- One trip `[0, 1]`, two depots with `r` vehicles each and zero pull-out and pull-in costs,
bound `B`. -/
private abbrev oneTrip (r B : ℕ) : MultipleDepotVehicleSchedulingInstance :=
  ([(0, 1)], [[0]], [[0]], [(r, [0], [0]), (r, [0], [0])], B)

/-- The cost of a schedule adds pull-out, consecutive-trip and pull-in costs. -/
example : scheduleCost (([(0, 1), (2, 3)], [[0, 1], [1, 0]], [[0, 5], [5, 0]],
    [(1, [2, 2], [3, 3]), (1, [0, 0], [0, 0])], 10) : MultipleDepotVehicleSchedulingInstance)
      0 [0, 1] = 2 + 5 + 3 := rfl

/-- Trip `0` ends at `1` and trip `1` starts at `2`, so `(0, 1)` is a feasible pair; `(1, 0)` is
not. -/
example : FeasiblePair (([(0, 1), (2, 3)], [[0, 1], [1, 0]], [[0, 0], [0, 0]],
      [(1, [0, 0], [0, 0]), (1, [0, 0], [0, 0])], 0) : MultipleDepotVehicleSchedulingInstance) 0 1 ∧
    ¬ FeasiblePair (([(0, 1), (2, 3)], [[0, 1], [1, 0]], [[0, 0], [0, 0]],
      [(1, [0, 0], [0, 0]), (1, [0, 0], [0, 0])], 0) : MultipleDepotVehicleSchedulingInstance)
      1 0 := by
  unfold FeasiblePair; decide

/-- One vehicle of depot `0` covers the trip at cost `0`. -/
private theorem one_feasible : MultipleDepotVehicleSchedulingFeasible (oneTrip 1 0) :=
  ⟨[(0, [0])], by unfold depots FeasiblePair; decide, by unfold numTrips; decide,
    by unfold depots; decide, by unfold scheduleCost depots; decide⟩

/-- With no vehicles at either depot, the schedule that covers the trip has nowhere to start. -/
private theorem none_infeasible : ¬ MultipleDepotVehicleSchedulingFeasible (oneTrip 0 0) := by
  rintro ⟨duties, hD, hperm, hr, -⟩
  obtain ⟨D, hDm⟩ : ∃ D, D ∈ duties := by
    cases duties with
    | nil => exact absurd hperm (by unfold numTrips; decide)
    | cons D _ => exact ⟨D, List.mem_cons_self⟩
  have hlt := (hD D hDm).1
  have hle := hr D.1 hlt
  have hpos : 0 < (duties.filter (fun E => E.1 = D.1)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hDm, by simp⟩)
  change D.1 < 2 at hlt
  have h0 : ((depots (oneTrip 0 0)).getD D.1 (0, [], [])).1 = 0 := by
    interval_cases h : D.1 <;> rfl
  omega

/-- The decision problem accepts the encoding of `oneTrip 1 0`. -/
example : multipleDepotVehicleSchedulingDec (bitEncode (oneTrip 1 0)) = true := by
  have hw : WellFormed (oneTrip 1 0) := by unfold WellFormed depots numTrips; decide
  simp [multipleDepotVehicleSchedulingDec, bitDecode_bitEncode, hw, one_feasible]

/-- It rejects the encoding of the well-formed instance `oneTrip 0 0`. -/
example : WellFormed (oneTrip 0 0) ∧
    multipleDepotVehicleSchedulingDec (bitEncode (oneTrip 0 0)) = false := by
  refine ⟨by unfold WellFormed depots numTrips; decide, ?_⟩
  simp [multipleDepotVehicleSchedulingDec, bitDecode_bitEncode, none_infeasible]

/-- Malformed: a single depot, though its one vehicle covers the trip. -/
example : MultipleDepotVehicleSchedulingFeasible
      (([(0, 1)], [[0]], [[0]], [(1, [0], [0])], 0) : MultipleDepotVehicleSchedulingInstance) ∧
    ¬ WellFormed (([(0, 1)], [[0]], [[0]], [(1, [0], [0])], 0) :
      MultipleDepotVehicleSchedulingInstance) :=
  ⟨⟨[(0, [0])], by unfold depots FeasiblePair; decide, by unfold numTrips; decide,
    by unfold depots; decide, by unfold scheduleCost depots; decide⟩,
    by unfold WellFormed depots numTrips; decide⟩

/-- Malformed: a trip with `σ = τ`, or a missing pull-in cost. -/
example : ¬ WellFormed (([(1, 1)], [[0]], [[0]], [(1, [0], [0]), (1, [0], [0])], 0) :
      MultipleDepotVehicleSchedulingInstance) ∧
    ¬ WellFormed (([(0, 1)], [[0]], [[0]], [(1, [0], []), (1, [0], [0])], 0) :
      MultipleDepotVehicleSchedulingInstance) := by
  unfold WellFormed depots numTrips; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipleDepotVehicleSchedulingDec [true] = false := by
  have h : bitDecode (α := MultipleDepotVehicleSchedulingInstance) [true] = none := rfl
  simp [multipleDepotVehicleSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling
