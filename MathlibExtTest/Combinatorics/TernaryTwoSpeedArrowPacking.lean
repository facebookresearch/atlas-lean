/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TernaryTwoSpeedArrowPacking
import Mathlib.Tactic

/-! # Packing clockwise evidence at two sampling lags

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, pp. 93–94. Vadhan discusses observations along graph walks. This optimization concerns a deterministic tour observed at two speeds with a shared ternary readout. -/

namespace TernaryTwoSpeedArrowPackingTest
open MathlibExt.Combinatorics.TernaryTwoSpeedArrowPacking

example : turn 2 0 = 1 ∧ turn 0 2 = -1 ∧ turn 1 1 = 0 := by decide

end TernaryTwoSpeedArrowPackingTest
