/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ResonantDoubleHitRetryBudget
import Mathlib.Tactic

/-! # Late changes in the preferred retry at a double-hit deadline

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan reduces failure by making fresh attempts. This allocation decision seeks one success on each of two arms and compares only the last available attempt. -/

namespace ResonantDoubleHitRetryBudgetTest
open MathlibExt.Probability.ResonantDoubleHitRetryBudget

example : gain (1/2) 1 2 = 33/8192 := by norm_num [gain]

end ResonantDoubleHitRetryBudgetTest
