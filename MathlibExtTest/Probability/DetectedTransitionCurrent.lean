/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DetectedTransitionCurrent
import Mathlib.Tactic

/-!
# Detecting arrivals preserves the rank of stationary current

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37.
-/

namespace DetectedTransitionCurrentTest
open Matrix Finset MathlibExt.Probability.DetectedTransitionCurrent

private def walk : Matrix (Fin 3) (Fin 3) ℚ := !![0,1,0; 0,0,1; 1,0,0]
private def hit : Matrix (Fin 3) (Fin 3) ℚ := !![1/3,1/2,1/6; 2/3,0,1/3; 1,0,0]
private def rate : Fin 3 → ℚ := ![1,1/2,1/3]

-- Now a forward transition can be seen in reverse after skips. Use the reweighted
-- stationary law, not the uniform one: the remaining oriented traffic is 1/18 per edge.
example : hit = walk * (diagonal rate + diagonal (fun i ↦ 1-rate i) * hit) ∧
    (∀ i : Fin 3, rate i/3 * hit i (i+1) - rate (i+1)/3 * hit (i+1) i = 1/18) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, walk, hit, rate, diagonal_apply]
  · intro i; fin_cases i <;> norm_num [hit, rate]

end DetectedTransitionCurrentTest
