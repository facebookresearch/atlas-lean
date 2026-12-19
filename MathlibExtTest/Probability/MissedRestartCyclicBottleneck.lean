/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MissedRestartCyclicBottleneck
import Mathlib.Tactic

/-! # Worst missed boundary in a repeated-trial tour

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, pp. 22–23. Vadhan discusses success amplification by repetition. This schedule model allows precisely one boundary at which the latent failure rate is not renewed. -/

namespace MissedRestartCyclicBottleneckTest
open MathlibExt.Probability.MissedRestartCyclicBottleneck

example : fee 1 (1/2) 1 1 = 10/9 ∧ fee 1 (1/2) 0 3 = 1 := by norm_num [fee]

end MissedRestartCyclicBottleneckTest
