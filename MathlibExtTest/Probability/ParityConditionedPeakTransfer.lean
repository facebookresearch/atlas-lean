/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ParityConditionedPeakTransfer
import Mathlib.Tactic

/-! # Worst atom after conditioning independent bits on parity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9, p. 173. Vadhan controls weak sources by their heaviest atom. Even-parity conditioning under a mean and box constraint is examined here. -/

namespace ParityConditionedPeakTransferTest
open MathlibExt.Probability.ParityConditionedPeakTransfer

example : score 1 (1/4) (1/4) 0 = 9/20 ∧ score 1 (1/2) 0 0 = 1/2 := by norm_num [score]

end ParityConditionedPeakTransferTest
