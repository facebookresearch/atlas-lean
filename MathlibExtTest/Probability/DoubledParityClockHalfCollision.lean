/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DoubledParityClockHalfCollision
import Mathlib.Tactic

/-! # A hidden clock doubling in parity counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetition, pp. 22–23. Vadhan uses independent repetitions. This comparison of single-label parities under two unobserved even clock lengths is derived here. -/

namespace DoubledParityClockHalfCollisionTest
open MathlibExt.Probability.DoubledParityClockHalfCollision

example : meter (5/18) 1 = meter (1/6) 2 ∧ meter (5/18) 1 ≠ meter (1/6) 1 := by
  norm_num [meter]

end DoubledParityClockHalfCollisionTest
