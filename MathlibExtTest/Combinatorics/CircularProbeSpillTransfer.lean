/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CircularProbeSpillTransfer
import Mathlib.Tactic

/-! # Periodic overflow and the first spare bucket

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hash lookups, pp. 66–67. Vadhan discusses hash buckets in static lookup. The circular spill model, its periodic boundary condition and the extra crossing count are proved here. -/

namespace CircularProbeSpillTransferTest
open MathlibExt.Combinatorics.CircularProbeSpillTransfer
example : spill [3,-2,-4] 0=0 ∧ cost [3,-2,-4] 1-cost [3,-2,-4] 0=2 := by decide
end CircularProbeSpillTransferTest
