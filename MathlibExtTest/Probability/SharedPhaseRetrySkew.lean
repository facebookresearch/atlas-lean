/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedPhaseRetrySkew
import Mathlib.Tactic

/-! # Intermittently shared phase in alternating retry cohorts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, repetition of randomized decisions, pp. 22–23. Vadhan discusses repeating randomized decisions. Alternating failure rates and intermittent phase sharing across restarts are derived here. -/

namespace SharedPhaseRetrySkewTest
open MathlibExt.Probability.SharedPhaseRetrySkew

example : (reads (1/4) (3/4) (1/2) (1/5)).2.2.1 = 21/80 := by norm_num [reads]

end SharedPhaseRetrySkewTest
