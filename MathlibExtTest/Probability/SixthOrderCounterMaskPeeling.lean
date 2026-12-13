/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SixthOrderCounterMaskPeeling
import Mathlib.Tactic

/-! # Mixed sign-mask contrasts of a noisy counter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, p. 76. Vadhan suggests signed frequency counters. The controlled pair masks, background cumulants and order-six identifiability are derived here. -/

namespace SixthOrderCounterMaskPeelingTest
open MathlibExt.Probability.SixthOrderCounterMaskPeeling

example : signals 2 1 1 2 3=(3,0,465) := by norm_num [signals]

end SixthOrderCounterMaskPeelingTest
