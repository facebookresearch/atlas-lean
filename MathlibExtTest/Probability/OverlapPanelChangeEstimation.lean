/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OverlapPanelChangeEstimation
import Mathlib.Tactic

/-! # Shared panels for a change in two finite means

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69. Vadhan samples a single oracle average. Here a change in means is estimated and deliberate coupling can help or hurt according to a signed covariance. -/

open MathlibExt.Probability.OverlapPanelChangeEstimation
namespace OverlapPanelChangeEstimationTest
-- Matching the same score table to itself eliminates all error when the single
-- position is shared. Two fresh labels have a nonzero mean squared difference.
private def f (b : Bool) : ℝ := if b then 1 else -1
example : risk f f (Equiv.refl Bool) [true] 0=0 ∧ risk f f (Equiv.refl Bool) [false] 0=2 := by
  norm_num [risk,MathlibExt.Probability.Causality.popMean,Fintype.sum_bool,f]
end OverlapPanelChangeEstimationTest
