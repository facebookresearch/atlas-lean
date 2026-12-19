/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PositiveTwoTickMinimaxClock
import Mathlib.Tactic

/-! # Minimax two-tick clocks under positivity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.3, Theorem 2.54, p. 39. Vadhan analyzes symmetric walk matrices by their eigenmodes. The interval minimax problem for a randomized clock and its positivity transition are derived here. -/

namespace PositiveTwoTickMinimaxClockTest
open MathlibExt.Probability.PositiveTwoTickMinimaxClock

example : response 0 (1/3) (2/3) (-1)=1/3 ∧ response 0 (1/3) (2/3) (1/2)=1/3 := by
  norm_num [response]

end PositiveTwoTickMinimaxClockTest
