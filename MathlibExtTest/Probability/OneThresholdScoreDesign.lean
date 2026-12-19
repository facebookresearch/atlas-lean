/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneThresholdScoreDesign
import Mathlib.Tactic

/-! # Optimal single-threshold design for unbiased ordered score readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, unbiased finite sampling of an oracle mean, p. 24; §3.5.4, second-moment bounds, pp. 68–69. Vadhan studies bounded oracle scores and the variance of averages. The single-threshold observation, joint design and risk optimum are proved here. -/

open MathlibExt.Probability.OneThresholdScoreDesign
namespace OneThresholdScoreDesignTest
-- Level one crosses exactly the first of two boundaries.
example : score 3 (fun i : Fin 2 ↦ if i=0 then 2 else 4) 1 = 5 := by
  norm_num [score,Fin.sum_univ_two]
end OneThresholdScoreDesignTest
