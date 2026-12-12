/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdjacentRootIntegerTail
import Mathlib.Tactic

/-! # Adjacent-root bounds for integer score tails

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, tail inequalities, pp. 21–23; §3.5.4, variance method, pp. 68–69. Vadhan bounds sample deviations using moment inequalities. The grid-adapted quadratic and the exact three-atom attainment criterion are derived here, without an independence hypothesis. -/

open MathlibExt.Probability.AdjacentRootIntegerTail
namespace AdjacentRootIntegerTailTest
-- Roots two and three give zero penalty. The off-tail score one contributes two,
-- while the threshold five contributes six to the unnormalized quadratic moment.
example : quad 2 2=0 ∧ quad 2 3=0 ∧ quad 2 1=2 ∧ quad 2 5=6 := by norm_num [quad]
end AdjacentRootIntegerTailTest
