/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LeastJitterResidueClock
import Mathlib.Tactic

/-! # A clock with uniform binary and ternary phases

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan represents walks by their transition laws. The simultaneous residue constraints and the minimum-jitter finite clock are derived here. -/

namespace LeastJitterResidueClockTest
open MathlibExt.Probability.LeastJitterResidueClock

example : law (1/2) (-2)=0 ∧ law (1/2) 2=1/6 := by norm_num [law]

end LeastJitterResidueClockTest
