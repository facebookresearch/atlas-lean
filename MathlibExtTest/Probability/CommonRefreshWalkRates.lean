/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonRefreshWalkRates
import Mathlib.Tactic

/-! # Common components of stochastic kernels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. Vadhan gives a regular-graph spectral contraction and a matrix decomposition whose residual need not be stochastic. The nonnegative common component and finite composition inequalities are proved here. -/

open MathlibExt.Probability.CommonRefreshWalkRates Finset
namespace CommonRefreshWalkRatesTest

-- Any two different rows overlap by 1/2, yet no destination belongs to all three supports.
-- After two steps all columns have minimum 1/4, so the common refresh probability is 3/4.
private noncomputable def P (i j : Fin 3) : ℝ := if i=j then 0 else 1/2

private lemma floor3 (f : Fin 3 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (min (f 1) (f 2)) := by
  apply le_antisymm (le_min (inf'_le _ (mem_univ _)) (le_min (inf'_le _ (mem_univ _))
    (inf'_le _ (mem_univ _))))
  apply le_inf'; intro i _; fin_cases i <;> simp

example : failure P = 1 ∧ failure (step P P) = 1/4 := by
  norm_num [MathlibExt.Probability.CommonRefreshWalkRates.failure,floorRow,floor3,step,P,Fin.sum_univ_succ]

end CommonRefreshWalkRatesTest
