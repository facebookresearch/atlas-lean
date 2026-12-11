/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.IntervalBudgetTestAdvantage
import Mathlib.Tactic

/-! # Ordered tests with a bounded acceptance-run budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1.1, Definition 7.1, p. 214; §6.1.1, Definition 6.2, p. 169. Vadhan restricts distinguishing tests by computational resources. Here the restriction is combinatorial, on the number of intervals, with no circuit-size claim. -/

open MathlibExt.Combinatorics.IntervalBudgetTestAdvantage
namespace IntervalBudgetTestAdvantageTest
-- Two profitable pieces separated by a deep deficit: one interval earns four,
-- while a two-interval test can select both pieces and earn seven.
example : opt false 1 [3,-9,4]=4 ∧ opt false 2 [3,-9,4]=7 := by norm_num [opt]
end IntervalBudgetTestAdvantageTest
