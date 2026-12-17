/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespanDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SingleServerTwoMachinesEqualSetupMakespanInstance) :
    singleServerTwoMachinesEqualSetupMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleServerTwoMachinesEqualSetupMakespanFeasible i := by
  simp [singleServerTwoMachinesEqualSetupMakespanDec, bitDecode_bitEncode]

/-- Under a single-server schedule, two jobs with positive setup times start their setups at
different times. -/
private theorem server_ne {n m : ℕ} {s p : Fin n → ℕ} {μ : Fin n → Fin m} {t : Fin n → ℕ}
    (h : IsSingleServerSchedule s p μ t) (j k : Fin n) (hjk : j ≠ k) (hsj : 0 < s j)
    (hsk : 0 < s k) : t j ≠ t k := by
  intro heq
  exact Finset.disjoint_left.mp (h.1 j k hjk) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨heq.ge, by omega⟩)

/-- Setup time `1`, two jobs of processing time `2`, and the bound `K`. -/
private abbrev two (K : ℕ) : SingleServerTwoMachinesEqualSetupMakespanInstance := (1, [2, 2], K)

/-- Job `0` is set up at `0` on machine `0` and job `1` at `1` on machine `1`; both are done
by `4`. -/
private theorem two_four_feasible : SingleServerTwoMachinesEqualSetupMakespanFeasible (two 4) :=
  ⟨![0, 1], ![0, 1], by unfold IsSingleServerSchedule; decide, by decide⟩

/-- The server sets up one job at a time, so one job starts its setup at `1` or later and
completes at `4` or later. -/
private theorem two_three_infeasible :
    ¬ SingleServerTwoMachinesEqualSetupMakespanFeasible (two 3) := by
  rintro ⟨μ, t, h, hK⟩
  have hne := server_ne h 0 1 (by decide) (by decide) (by decide)
  have h0 : t 0 + 1 + 2 ≤ 3 := hK 0
  have h1 : t 1 + 1 + 2 ≤ 3 := hK 1
  omega

/-- The decision problem accepts the encoding of `two 4`. -/
example : singleServerTwoMachinesEqualSetupMakespanDec (bitEncode (two 4)) = true := by
  simp [singleServerTwoMachinesEqualSetupMakespanDec, bitDecode_bitEncode, WellFormed,
    two_four_feasible]

/-- It rejects the encoding of `two 3`. -/
example : singleServerTwoMachinesEqualSetupMakespanDec (bitEncode (two 3)) = false := by
  simp [singleServerTwoMachinesEqualSetupMakespanDec, bitDecode_bitEncode, two_three_infeasible]

/-- Every instance is well formed. -/
example (i : SingleServerTwoMachinesEqualSetupMakespanInstance) : WellFormed i := trivial

/-- Two jobs on one machine may not overlap: job `1`, set up at `1`, would run while job `0`
is processed on `[1, 3)`. -/
example : ¬ IsSingleServerSchedule (fun _ => 1) ![2, 2] (![0, 0] : Fin 2 → Fin 2) ![0, 1] := by
  unfold IsSingleServerSchedule; decide

/-- The server may not set up two jobs at once, even on different machines. -/
example : ¬ IsSingleServerSchedule (fun _ => 1) ![2, 2] (![0, 1] : Fin 2 → Fin 2) ![0, 0] := by
  unfold IsSingleServerSchedule; decide

/-- On one machine the second job may start its setup when the first completes. -/
example : IsSingleServerSchedule (fun _ => 1) ![2, 2] (![0, 0] : Fin 2 → Fin 2) ![0, 3] := by
  unfold IsSingleServerSchedule; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleServerTwoMachinesEqualSetupMakespanDec [true] = false := by
  have h : bitDecode (α := SingleServerTwoMachinesEqualSetupMakespanInstance) [true] = none := rfl
  simp [singleServerTwoMachinesEqualSetupMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
