/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaverStepsFour.Checker
import CSLibExt.Computability.BusyBeaverStepsFour.Batch8.OneLow.High
import CSLibExt.Computability.BusyBeaverStepsFour.Batch8.OneLow.Low

/-!
# Four-state search: row 8, initial write one, indices 0–7

The certificate batches of this part are checked in two quarters.
-/

namespace Cslib.BusyBeaverWanted.busyBeaverSteps_four_wanted

public theorem checkedRow8OneLow (k : Fin 8) : BatchCertified 1 8 (k.castAdd 8) := by
  by_cases h : k.val < 4
  · let j : Fin 4 := ⟨k.val, h⟩
    have he : j.castAdd 4 = k := Fin.ext rfl
    rw [← he]
    exact checkedRow8OneLowLow j
  · let j : Fin 4 := ⟨k.val - 4, by have := k.isLt; omega⟩
    have he : j.addNat 4 = k := Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_lt h))
    rw [← he]
    exact checkedRow8OneLowHigh j

end Cslib.BusyBeaverWanted.busyBeaverSteps_four_wanted
