/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaverStepsFour.Checker
import all CSLibExt.Computability.BusyBeaverStepsFour.Batch8.Certify
import all CSLibExt.Computability.BusyBeaverStepsFour.Checker
meta import all CSLibExt.Computability.BusyBeaverStepsFour.Checker

/-! # Four-state search: row 8, initial write zero, indices 12–15 -/

namespace Cslib.BusyBeaverWanted.busyBeaverSteps_four_wanted

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks each of the 64 subtrees in this part.
public theorem checkedRow8ZeroHighHigh (k : Fin 4) :
    BatchCertified 0 8 ((k.addNat 4).addNat 8) := by
  checkFourStateBatch8Part 0 12 k

end Cslib.BusyBeaverWanted.busyBeaverSteps_four_wanted
