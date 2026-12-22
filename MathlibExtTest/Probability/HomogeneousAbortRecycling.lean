/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HomogeneousAbortRecycling
import Mathlib.Tactic

/-! # Bias-uniform work penalty for restarting silent homogeneous blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, iid-bit sources and Definition 6.1, pp. 167–168. Vadhan describes pair extraction under unknown iid-bit bias. The sharp relative cost of restarting versus multilevel silent-block recycling is proved here. -/

namespace HomogeneousAbortRecyclingTest
open MathlibExt.Probability.HomogeneousAbortRecycling

private theorem restart (u v c : ℝ) (pos : 0 ≤ u + v) (lt : u + v < 1) :
    work 0 u v c = (1-(u+v))⁻¹*c := by
  rw [work, tsum_mul_right, tsum_geometric_of_lt_one pos lt]

-- The biased base round has more silence than the fair one, but it gains less
-- from recycling the two different types of silence.
example : work 0 (1/9) (4/9) 1 / work 1 (1/9) (4/9) 1 = 8/7 ∧
    work 0 (1/4) (1/4) 1 / work 1 (1/4) (1/4) 1 = 7/6 ∧ factor 2 2 = 127/108 := by
  change work 0 _ _ _ / work 0 _ _ _ = _ ∧ work 0 _ _ _ / work 0 _ _ _ = _ ∧ _
  rw [restart (1/9) (4/9) 1 (by norm_num) (by norm_num),
    restart ((1/9)^2) ((4/9)^2) _ (by norm_num) (by norm_num),
    restart (1/4) (1/4) 1 (by norm_num) (by norm_num),
    restart ((1/4)^2) ((1/4)^2) _ (by norm_num) (by norm_num)]
  norm_num [factor]

end HomogeneousAbortRecyclingTest
