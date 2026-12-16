/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind

/-!
# Tests for the expectation under a bind of probability mass functions

* Draw `i` uniformly from `Fin 2`, then `0` when `i = 0` and a uniform point of `Fin 2` otherwise:
  the indicator of `1` has expectation `1 / 2 * 0 + 1 / 2 * 1 / 2 = 1 / 4`.
* Under the uniform distribution on `Fin 4`, `a ↦ 1 + a` has expectation `1 + 3 / 2`.
-/

@[expose] public section

/-- A two-stage experiment on `Fin 2`. -/
example : ((PMF.uniformFintype (Fin 2)).bind fun i =>
    if i = 0 then PMF.pure 0 else PMF.uniformFintype (Fin 2)).expect
      (fun j => if j = 1 then (1 : ℝ) else 0) = 1 / 4 := by
  rw [PMF.expect_bind, PMF.expect_uniformOfFintype]
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, PMF.expect_eq_sum,
    PMF.pure_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  norm_num

/-- A constant shift of the identity on `Fin 4` under the uniform distribution. -/
example : (PMF.uniformFintype (Fin 4)).expect (fun i => 1 + (i.val : ℝ)) = 1 + 3 / 2 := by
  rw [PMF.expect_const_add, PMF.expect_uniformOfFintype]
  norm_num [Fin.sum_univ_four]
