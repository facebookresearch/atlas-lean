/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClampedCurvatureHiddenSum
import Mathlib.Tactic

/-! # Oracle sum with a clamped curvature budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an oracle average. The discrete curvature constraint and sharp extremal missing sum are derived here. -/

namespace ClampedCurvatureHiddenSumTest
open MathlibExt.Probability.ClampedCurvatureHiddenSum

example : area 4 (fun i ↦ if i=2 then -2 else if i=0 ∨ i=4 then 1 else 0) = 4 := by
  norm_num [area,Finset.sum_range_succ]

end ClampedCurvatureHiddenSumTest
