/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaverStepsFour.Checker
import CSLibExt.Computability.BusyBeaverStepsFour.Batch8.OneHigh
import CSLibExt.Computability.BusyBeaverStepsFour.Batch8.OneLow
import CSLibExt.Computability.BusyBeaverStepsFour.Batch8.ZeroHigh
import CSLibExt.Computability.BusyBeaverStepsFour.Batch8.ZeroLow

/-!
# Four-state Busy Beaver search, branch 8

The certificate batches for the second transition choice numbered 8 are checked in four parts.
-/

namespace Cslib.BusyBeaverWanted.busyBeaverSteps_four_wanted

public theorem checkedRow8 (w : Fin 2) (k : Fin 16) : BatchCertified w 8 k := by
  by_cases h : k.val < 8
  · let j : Fin 8 := ⟨k.val, h⟩
    have he : j.castAdd 8 = k := Fin.ext rfl
    rw [← he]
    fin_cases w
    · exact checkedRow8ZeroLow j
    · exact checkedRow8OneLow j
  · let j : Fin 8 := ⟨k.val - 8, by have := k.isLt; omega⟩
    have he : j.addNat 8 = k := Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_lt h))
    rw [← he]
    fin_cases w
    · exact checkedRow8ZeroHigh j
    · exact checkedRow8OneHigh j

end Cslib.BusyBeaverWanted.busyBeaverSteps_four_wanted
