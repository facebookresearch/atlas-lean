/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DoubleHashBridgeReadout
import Mathlib.Tactic

/-! # Bridge criterion for two-table load readout

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21 and dictionary hashing, pp. 64, 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses dictionary hash addresses and a stream frequency-moment sketch. The two additive bucket tables and bridge readout theorem are proved here. -/

open MathlibExt.Combinatorics.DoubleHashBridgeReadout
namespace DoubleHashBridgeReadoutTest
-- Two parallel keys are indistinguishable after aggregating either bucket table.
example : balance (fun _ : Bool ↦ ()) (fun _ ↦ ()) (fun b ↦ if b then 1 else 0)=
    balance (fun _ : Bool ↦ ()) (fun _ ↦ ()) (fun b ↦ if b then 0 else 1) := by
  funext z; cases z <;> simp [balance]
end DoubleHashBridgeReadoutTest
