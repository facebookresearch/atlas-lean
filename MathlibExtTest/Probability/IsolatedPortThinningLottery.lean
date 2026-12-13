/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IsolatedPortThinningLottery
import Mathlib.Tactic

/-! # Optimal thinning against one or many witnesses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126. Vadhan considers whether a neighbor is incident to exactly one selected edge. This randomized gating design with hidden arity is derived here. -/

namespace IsolatedPortThinningLotteryTest
open MathlibExt.Probability.IsolatedPortThinningLottery

example : crowded 1 (1/3)=32/81 ∧ crowded 1 1=0 := by norm_num [crowded]

end IsolatedPortThinningLotteryTest
