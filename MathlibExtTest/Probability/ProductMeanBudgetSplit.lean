/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProductMeanBudgetSplit
import Mathlib.Tactic

/-! # Sampling budgets for a product estimate

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan estimates one oracle mean. The independent product, exact interaction variance and discrete budget rule here are derived for a different estimand. -/

open MathlibExt.Probability.ProductMeanBudgetSplit
namespace ProductMeanBudgetSplitTest
-- For variance numerators 4,1 and four total probes, the split (2,2) beats (3,1):
-- including the product interaction makes the variance 7/2 rather than 11/3.
example : risk 4 1 2 2 = 7/2 ∧ risk 4 1 3 1 = 11/3 := by norm_num [risk]
end ProductMeanBudgetSplitTest
