/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PermutedEdgeScoreVariance
import Mathlib.Tactic

/-! # Variance of a random permutation matching

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, variance expansion, pp. 68–69; §4.1.3, Lemma 4.15, pp. 89–90. Vadhan expands sampling variance and compares bipartite edge counts. This experiment samples a perfect assignment rather than independent edges or a rectangular vertex set. -/

open MathlibExt.Combinatorics.PermutedEdgeScoreVariance MathlibExt.Combinatorics.SquareAssignment
namespace PermutedEdgeScoreVarianceTest
-- On two rows and two columns this centered checkerboard has possible scores +2
-- and -2. The residual squared norm is four and the population-size factor is one.
private def d (a b : Bool) : ℝ := if a=b then 1 else -1
example : permValue (Matrix.of d) (Equiv.refl Bool)=2 ∧
    permValue (Matrix.of d) (Equiv.swap false true)= -2 := by
  norm_num [permValue,d,Fintype.sum_bool,Equiv.swap_apply_def]
end PermutedEdgeScoreVarianceTest
