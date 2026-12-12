/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespanDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespan

open MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
  (SingleServerTwoMachinesEqualSetupMakespanInstance
    SingleServerTwoMachinesEqualSetupMakespanFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SingleServerTwoMachinesEqualSetupMakespanInstance) :
    singleServerTwoMachinesUnitSetupMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleServerTwoMachinesEqualSetupMakespanFeasible i := by
  simp [singleServerTwoMachinesUnitSetupMakespanDec, bitDecode_bitEncode]

/-- Under a single-server schedule, two jobs with positive setup times start their setups at
different times. -/
private theorem server_ne {n m : ℕ} {s p : Fin n → ℕ} {μ : Fin n → Fin m} {t : Fin n → ℕ}
    (h : SingleServerTwoMachinesEqualSetupMakespan.IsSingleServerSchedule s p μ t) (j k : Fin n)
    (hjk : j ≠ k) (hsj : 0 < s j) (hsk : 0 < s k) : t j ≠ t k := by
  intro heq
  exact Finset.disjoint_left.mp (h.1 j k hjk) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨heq.ge, by omega⟩)

/-- Setup time `s`, two jobs of processing time `2`, and the bound `K`. -/
private abbrev two (s K : ℕ) : SingleServerTwoMachinesEqualSetupMakespanInstance := (s, [2, 2], K)

/-- Job `0` is set up at `0` on machine `0` and job `1` at `1` on machine `1`; both are done
by `4`. -/
private theorem two_four_feasible : SingleServerTwoMachinesEqualSetupMakespanFeasible (two 1 4) :=
  ⟨![0, 1], ![0, 1],
    by unfold SingleServerTwoMachinesEqualSetupMakespan.IsSingleServerSchedule; decide, by decide⟩

/-- One job starts its setup at `1` or later and completes at `4` or later. -/
private theorem two_three_infeasible :
    ¬ SingleServerTwoMachinesEqualSetupMakespanFeasible (two 1 3) := by
  rintro ⟨μ, t, h, hK⟩
  have hne := server_ne h 0 1 (by decide) (by decide) (by decide)
  have h0 : t 0 + 1 + 2 ≤ 3 := hK 0
  have h1 : t 1 + 1 + 2 ≤ 3 := hK 1
  omega

/-- The decision problem accepts the encoding of `two 1 4`. -/
example : singleServerTwoMachinesUnitSetupMakespanDec (bitEncode (two 1 4)) = true := by
  have hw : WellFormed (two 1 4) := ⟨trivial, rfl⟩
  simp [singleServerTwoMachinesUnitSetupMakespanDec, bitDecode_bitEncode, hw, two_four_feasible]

/-- It rejects the encoding of the well-formed instance `two 1 3`. -/
example : WellFormed (two 1 3) ∧
    singleServerTwoMachinesUnitSetupMakespanDec (bitEncode (two 1 3)) = false :=
  ⟨⟨trivial, rfl⟩, by
    simp [singleServerTwoMachinesUnitSetupMakespanDec, bitDecode_bitEncode, two_three_infeasible]⟩

/-- Malformed: setup time `2`. The feasibility predicate alone accepts it with the bound `6`
(setups at `0` and `2`). -/
example : SingleServerTwoMachinesEqualSetupMakespanFeasible (two 2 6) ∧ ¬ WellFormed (two 2 6) ∧
    singleServerTwoMachinesUnitSetupMakespanDec (bitEncode (two 2 6)) = false := by
  have hw : ¬ WellFormed (two 2 6) := fun h => absurd h.2 (by decide)
  refine ⟨⟨![0, 1], ![0, 2],
    by unfold SingleServerTwoMachinesEqualSetupMakespan.IsSingleServerSchedule; decide,
    by decide⟩, hw, ?_⟩
  simp [singleServerTwoMachinesUnitSetupMakespanDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleServerTwoMachinesUnitSetupMakespanDec [true] = false := by
  have h : bitDecode (α := SingleServerTwoMachinesEqualSetupMakespanInstance) [true] = none := rfl
  simp [singleServerTwoMachinesUnitSetupMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespan
