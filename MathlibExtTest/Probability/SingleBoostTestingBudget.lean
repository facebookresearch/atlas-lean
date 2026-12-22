/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleBoostTestingBudget
import Mathlib.Tactic

/-! # Testing two laws after a common one-atom tilt

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan defines statistical distance using event probabilities. This problem permits changing a common boost before testing, so the two normalizers move differently. -/

namespace SingleBoostTestingBudgetTest
open MathlibExt.Probability.SingleBoostTestingBudget

example : advantage 4 1 (1/4) (16/25) (1/11) = 121/300 ∧
    advantage 4 1 1 1 (1/2) = 1/3 := by norm_num [advantage]

end SingleBoostTestingBudgetTest
