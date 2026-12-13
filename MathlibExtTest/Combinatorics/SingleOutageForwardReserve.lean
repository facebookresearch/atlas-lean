/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SingleOutageForwardReserve
import Mathlib.Tactic

/-! # Capacity reserve for consecutive bucket spills

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan describes a static address table. The divisible-load forward-spill model, unknown outage and sharp reserve rule are derived here. -/

namespace SingleOutageForwardReserveTest
open MathlibExt.Combinatorics.SingleOutageForwardReserve

example : spill (fun _ ↦ 2) (fun _ ↦ 1) 1 0 3=2 := by norm_num [spill]

end SingleOutageForwardReserveTest
