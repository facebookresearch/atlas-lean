/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BalancedSketchSkewTransfers
import Mathlib.Tactic

/-! # Balanced interventions in a biased sign sketch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, p. 76. Vadhan estimates a frequency moment with a signed streaming counter. This inverse uses only balanced transfers and two cumulant contrasts. -/

namespace BalancedSketchSkewTransfersTest
open MathlibExt.Probability.BalancedSketchSkewTransfers

example : change (1/2) 2 2 1=(12,-108) := by norm_num [change]

end BalancedSketchSkewTransfersTest
