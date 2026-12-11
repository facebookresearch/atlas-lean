/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnseenCategoryImputationRisk
import Mathlib.Tactic

/-! # Risk from unvisited categories in a sample

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69. Vadhan estimates an oracle average. This alternative rule counts each observed category once and uses a fallback score on unobserved categories. -/

open MathlibExt.Probability.UnseenCategoryImputationRisk
namespace UnseenCategoryImputationRiskTest
-- A sample visiting false twice leaves only the true category's default error.
-- A repeated observation is not charged twice.
example : error (fun b : Bool ↦ if b then 3 else -2) (fun _ : Fin 2 ↦ false)=3 := by
  norm_num [error,Fintype.sum_bool]
end UnseenCategoryImputationRiskTest
