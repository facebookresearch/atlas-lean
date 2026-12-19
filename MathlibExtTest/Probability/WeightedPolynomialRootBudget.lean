/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WeightedPolynomialRootBudget
import Mathlib.Tactic

/-! # Biased sampling in polynomial identity tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Lemma 2.4 and its univariate case, p. 14. Vadhan gives the root-count bound and the uniform sampling estimate. The weighted optimization and exact attainment by a root product are derived here. -/

open MathlibExt.Probability.WeightedPolynomialRootBudget Polynomial Finset
namespace WeightedPolynomialRootBudgetTest
-- On three rational points with masses 1/2, 1/3 and 1/6, the polynomial selecting the
-- two heaviest roots has failure probability 5/6 rather than the uniform bound 2/3.
private noncomputable def w (x : ℚ) : ℝ := if x=0 then 1/2 else if x=1 then 1/3 else 1/6
example : fail {0,1,2} w (X*(X-1)) = 5/6 := by norm_num [fail,w,sum_filter]
end WeightedPolynomialRootBudgetTest
