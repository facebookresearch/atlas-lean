/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PlaneCurveTaylor

/-! Tests for `MathlibExt.RingTheory.MvPolynomial.PlaneCurveTaylor`. -/

namespace PlaneCurveTaylorTest

open MvPolynomial

#check @mem_span_X_sub_C_sq_of_eval_eq_zero_of_eval_pderiv_eq_zero

/-- The node `y² = x²` lies in the square of the ideal of the origin. -/
example : (X 1 ^ 2 - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ∈
    Ideal.span (Set.range fun i => X i - C ((0 : Fin 2 → ℚ) i)) ^ 2 := by
  refine mem_span_X_sub_C_sq_of_eval_eq_zero_of_eval_pderiv_eq_zero _ 0 (by simp) fun i => ?_
  fin_cases i <;> simp [pderiv_X]

end PlaneCurveTaylorTest
