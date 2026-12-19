/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConcordantRetryHiddenAge
import Mathlib.Tactic

/-! # Unknown launch age in concordance-selected retry curves

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2, one-sided error reduction by repetition, p. 19. Vadhan amplifies one-sided tests by repetition. Here class reuse and an agreement-selected second cohort calibrate an unknown retry origin. -/

namespace ConcordantRetryHiddenAgeTest
open MathlibExt.Probability.ConcordantRetryHiddenAge

example : pair (1/4) (1/2) 2 1 4 1 2 0 0=(6,9/2) := by norm_num [pair]

end ConcordantRetryHiddenAgeTest
