/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneOrientedOracleCycleAnchor
import Mathlib.Tactic

/-! # An oriented anchor for score reassignment bills

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan approximates a finite oracle mean. The access-weight and score reassignment experiment and its inverse are derived here. -/

namespace OneOrientedOracleCycleAnchorTest
open MathlibExt.Probability.OneOrientedOracleCycleAnchor

example : swap (fun x : ℝ ↦ x+1) (fun x ↦ x^2) 1 3=16 := by norm_num [swap]

end OneOrientedOracleCycleAnchorTest
