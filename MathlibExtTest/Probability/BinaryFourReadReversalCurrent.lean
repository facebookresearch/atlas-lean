/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BinaryFourReadReversalCurrent
import Mathlib.Tactic

/-! # Four-read reversal current of stationary binary observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite random walks, pp. 35–37; §6.1.1, Definition 6.2, p. 169. Vadhan discusses finite walks and statistical difference. The short binary reversal signature is proved here. -/

open MathlibExt.Probability.BinaryFourReadReversalCurrent
namespace BinaryFourReadReversalCurrentTest
-- The oriented witness word and its reversal have opposite signs.
example : direction false false true false=1 ∧ direction false true false false= -1 := by decide
end BinaryFourReadReversalCurrentTest
