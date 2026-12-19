/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClosedTraceSpeedTies
import Mathlib.Tactic

/-! # Speed ties between individual closed trajectories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17, p. 93. Vadhan studies ordered observations along graph walks. The likelihood tie bound for a two-state speed sweep is local. -/

namespace ClosedTraceSpeedTiesTest
open MathlibExt.Probability.ClosedTraceSpeedTies

example : weight (3/4) 2 1 0 (1/4) > weight (3/4) 1 0 3 (1/4) := by norm_num [weight]

end ClosedTraceSpeedTiesTest
