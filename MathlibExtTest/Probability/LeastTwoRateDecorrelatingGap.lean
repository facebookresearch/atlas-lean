/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LeastTwoRateDecorrelatingGap
import Mathlib.Tactic

/-! # Shortest exact random clock for two negative modes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2–2.4.3, pp. 36–40. Vadhan describes the spectral action of a walk. The optimized finite law on observation gaps cancels two prescribed modes. -/

namespace LeastTwoRateDecorrelatingGapTest
open MathlibExt.Probability.LeastTwoRateDecorrelatingGap

example : charge (1/3) (1/2) 2 = 0 ∧ charge (1/3) (1/2) 3 = 2 := by norm_num [charge]

end LeastTwoRateDecorrelatingGapTest
