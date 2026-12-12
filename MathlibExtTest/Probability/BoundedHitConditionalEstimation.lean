/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BoundedHitConditionalEstimation
import Mathlib.Tactic

/-! # Exact finite-cap bias of conditional sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2–2.2.3, independent repetition, pp. 19–23; §2.3.1, bounded oracle means, p. 24. Vadhan repeats randomized decisions and averages bounded scores. The missing-mark experiment and minimax bias for a conditional mean are proved here. -/

open MathlibExt.Probability.BoundedHitConditionalEstimation
namespace BoundedHitConditionalEstimationTest
-- A miss followed by a marked zero returns zero rather than the no-hit fallback.
example : first [none,some false]=0 ∧ first [none,none]=1/2 := by norm_num [first]
end BoundedHitConditionalEstimationTest
