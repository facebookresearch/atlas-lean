/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ProfitableRelayTransferLength
import Mathlib.Tactic

/-! # Shortest profitable directory relay

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan describes a static address table. The toll-adjusted coalition criterion for moving directory entries is proved here. -/

namespace ProfitableRelayTransferLengthTest
open MathlibExt.Combinatorics.ProfitableRelayTransferLength

example : gain 3 (fun i ↦ if i=0 then 3 else if i=1 then 2 else 1)
    (fun _ ↦ 0) {(0,2)} = 2 := by decide

end ProfitableRelayTransferLengthTest
