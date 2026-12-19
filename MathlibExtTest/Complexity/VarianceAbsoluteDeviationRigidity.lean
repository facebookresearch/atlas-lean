/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.VarianceAbsoluteDeviationRigidity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (p x : I → ℝ) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (j : I) (pj : 0 < p j) (left : -1 < x j)
    (right : x j < 1) (neq : x j ≠ ∑ i, p i * x i) :
    (∑ i, p i * (x i - ∑ l, p l*x l)^2) < ∑ i, p i * |x i - ∑ l,p l*x l| := by
  have b := variance_absolute_deviation_rigidity p x hp mass hx
  refine lt_of_le_of_ne b.2.1 fun eq => ?_
  rcases b.2.2.1.mp eq.symm j pj with h|h|h
  · exact left.ne' h
  · exact neq h
  · exact right.ne h

/-- Equality case: weights `(1/6, 1/2, 1/3)` on `(-1, 1/3, 1)` have mean `1/3`, and the variance
and the mean absolute deviation are both `4/9`. -/
example :
    let p : Fin 3 → ℝ := ![1/6, 1/2, 1/3]
    let x : Fin 3 → ℝ := ![-1, 1/3, 1]
    (∑ i, p i * |x i - ∑ l, p l*x l|) = ∑ i, p i * (x i - ∑ l, p l*x l)^2 := by
  intro p x
  have hp : ∀ i, 0 ≤ p i := by intro i; fin_cases i <;> norm_num [p]
  have mass : ∑ i, p i = 1 := by simp [p, Fin.sum_univ_three]; norm_num
  have hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; fin_cases i <;> norm_num [x]
  have m : ∑ l, p l*x l = 1/3 := by simp [p, x, Fin.sum_univ_three]; norm_num
  refine (variance_absolute_deviation_rigidity p x hp mass hx).2.2.1.mpr ?_
  intro i _; rw [m]; fin_cases i <;> norm_num [x]

/-- The sign formula needs signs only at positive-mass indices: weights `(1/2, 1/2, 0)` on
`(-1, 1, 1/2)`. -/
example :
    let p : Fin 3 → ℝ := ![1/2, 1/2, 0]
    let x : Fin 3 → ℝ := ![-1, 1, 1/2]
    (∑ i, p i * (x i - ∑ l, p l*x l)^2) =
      2 * ∑ i, ∑ j, if x i = x j then 0 else p i*p j := by
  intro p x
  have hp : ∀ i, 0 ≤ p i := by intro i; fin_cases i <;> norm_num [p]
  have mass : ∑ i, p i = 1 := by simp [p, Fin.sum_univ_three]; norm_num
  have hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; fin_cases i <;> norm_num [x]
  refine (variance_absolute_deviation_rigidity p x hp mass hx).2.2.2.1 ?_
  intro i hi; fin_cases i
  · norm_num [x]
  · norm_num [x]
  · norm_num [p] at hi
