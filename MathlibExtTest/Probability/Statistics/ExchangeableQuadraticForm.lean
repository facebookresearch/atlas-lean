/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.ExchangeableQuadraticForm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open MathlibExt.Probability.Statistics.ExchangeableQuadraticForm

-- The five tensor coefficients really represent their named equality patterns.
example (m4 m31 m22 m211 m1111 : ℝ) :
    fourthMomentKernel m4 m31 m22 m211 m1111 (0 : Fin 4) 1 2 3 = m1111 := by
  norm_num [fourthMomentKernel]

example (m4 m31 m22 m211 m1111 : ℝ) :
    fourthMomentKernel m4 m31 m22 m211 m1111 (0 : Fin 4) 0 0 1 = m31 := by
  norm_num [fourthMomentKernel]
  ring

example (m4 m31 m22 m211 m1111 : ℝ) :
    fourthMomentKernel m4 m31 m22 m211 m1111 (0 : Fin 4) 0 1 1 = m22 := by
  norm_num [fourthMomentKernel]
  ring

example (m4 m31 m22 m211 m1111 : ℝ) :
    fourthMomentKernel m4 m31 m22 m211 m1111 (0 : Fin 4) 0 1 2 = m211 := by
  norm_num [fourthMomentKernel]

example (m4 m31 m22 m211 m1111 : ℝ) :
    fourthMomentKernel m4 m31 m22 m211 m1111 (0 : Fin 4) 0 0 0 = m4 := by
  norm_num [fourthMomentKernel]
  ring

-- A nonzero symmetric matrix with zero row sums. In dimension two the
-- three/four-distinct contributions cancel, for arbitrary unused moments.
example (m4 m31 m22 m211 m1111 : ℝ) :
    let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else -1
    (∑ i, ∑ j, ∑ k, ∑ l,
      A i j * A k l * fourthMomentKernel m4 m31 m22 m211 m1111 i j k l) =
      2 * m4 - 8 * m31 + 6 * m22 := by
  classical
  intro A
  have hs : ∀ i j, A i j = A j i := by intros; simp [A, eq_comm]
  have hr : ∀ i, ∑ j, A i j = 0 := by
    intro i
    fin_cases i <;> norm_num [A, Fin.sum_univ_two]
  have h := contract_fourthMomentKernel A hs hr m4 m31 m22 m211 m1111
  convert h using 1
  norm_num [A, Fin.sum_univ_two]

#print axioms contract_fourthMomentKernel
#print axioms sq_quadraticForm
