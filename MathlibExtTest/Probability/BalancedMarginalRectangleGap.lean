/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BalancedMarginalRectangleGap
import Mathlib.Tactic

/-! # Rectangle advantage with matched marginals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1.1, Definition 7.1, p. 214; §8.2.1, combinatorial rectangles, p. 292; §6.1.1, Definition 6.2, p. 169. Vadhan defines restricted-test indistinguishability and describes combinatorial rectangles. This two-row matched-marginal extremum is proved here. -/

open MathlibExt.Probability.BalancedMarginalRectangleGap
namespace BalancedMarginalRectangleGapTest
-- A checkerboard discrepancy has zero row and column totals. Its best rectangle takes one cell.
private def d (b y : Bool) : ℝ := if b=y then 1 else -1
example : gap d {false} {false}=1 ∧ gap d {false,true} {false}=0 := by norm_num [gap,d]
end BalancedMarginalRectangleGapTest
