/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkedReturnGateSensitivity
import Mathlib.Tactic

/-! # Sensitivity of a marked retry transition

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes walks by transition probabilities. The retry detector and its sharp lower sensitivity are derived here. -/

namespace MarkedReturnGateSensitivityTest
open MathlibExt.Probability.MarkedReturnGateSensitivity

example : bins (1/2) (1/4) (1/4) (1/2) = (1/8,1/8,1/128) := by norm_num [bins]

end MarkedReturnGateSensitivityTest
