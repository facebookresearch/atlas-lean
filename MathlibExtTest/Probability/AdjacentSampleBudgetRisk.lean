/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdjacentSampleBudgetRisk
import Mathlib.Tactic

/-! # Adjacent sample sizes at a mean budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance calculation, pp. 68–69. Vadhan analyzes fixed numbers of samples. The random-budget optimization here assumes the conditional variance law and records the full penalty for sampling outside the two adjacent sizes. -/

open MathlibExt.Probability.AdjacentSampleBudgetRisk
namespace AdjacentSampleBudgetRiskTest
-- A mean sample budget of 3/2 is met by an equal mixture of 1 and 2 draws. For
-- unit variance the attainable risk is 3/4, strictly above the continuous bound 2/3.
example : line 1 (3/2)=3/4 ∧ (2/3:ℝ)<line 1 (3/2) := by norm_num [line]
end AdjacentSampleBudgetRiskTest
