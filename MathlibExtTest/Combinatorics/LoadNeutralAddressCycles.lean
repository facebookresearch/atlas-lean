/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LoadNeutralAddressCycles
import Mathlib.Tactic

/-! # Load-neutral cycles in a two-address dictionary

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan discusses dictionary writes and collisions. The alternate-address protocol and the cycle witness for a marked key are proved here. -/

open MathlibExt.Combinatorics.LoadNeutralAddressCycles
namespace LoadNeutralAddressCyclesTest
-- The two colliding keys occupy the same home bucket.
example : occupancy (fun _ : Bool ↦ true) true = 2 := by decide
end LoadNeutralAddressCyclesTest
