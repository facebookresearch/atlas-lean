/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdjacentSampleScoreRisk
import Mathlib.Tactic

/-! # A moment recursion for sums of adjacent-pair scores

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, pp. 68–69. Vadhan considers sampling averages and their second moments. The adjacent-pair identity and zero-growth criterion are proved here. -/

open MathlibExt.Probability.AdjacentSampleScoreRisk
namespace AdjacentSampleScoreRiskTest
-- For the difference score on a fair bit, two consecutive pairs cancel at their common bit.
private noncomputable def p (_ : Bool) : ℝ := 1/2
private def g (a b : Bool) : ℝ := (if a then 1 else 0)-(if b then 1 else 0)
example : (moments p g 2 false).2=1/2 := by norm_num [moments,p,g,Fintype.sum_bool]
end AdjacentSampleScoreRiskTest
