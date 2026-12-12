/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.SingularQuadraticSolutions

open Real

-- Values on opposite half-lines are independent, even after specifying the initial value at zero.
example {f : ℝ → ℝ} (hd : Differentiable ℝ f) (he : ∀ x, x * deriv f x = 2 * f x) :
    f (-2) = 4 * f (-1) ∧ f 0 = 0 ∧ f 3 = 9 * f 1 := by
  have H := (singular_quadratic_ode_iff_piecewise f).mp ⟨hd, he⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := H (-2); norm_num at h; linarith
  · simpa using H 0
  · have h := H 3; norm_num at h; linarith

-- A visibly nonpolynomial solution: zero to the left, a parabola to the right.
example : let f := fun x : ℝ ↦ (if x < 0 then 0 else 3) * x ^ 2
    Differentiable ℝ f ∧ (∀ x, x * deriv f x = 2 * f x) ∧ ¬DifferentiableAt ℝ (deriv f) 0 := by
  let f := fun x : ℝ ↦ (if x < 0 then 0 else 3) * x ^ 2
  have H : Differentiable ℝ f ∧ ∀ x, x * deriv f x = 2 * f x := by
    apply (singular_quadratic_ode_iff_piecewise f).mpr
    intro x; norm_num [f]
  exact ⟨H.1, H.2, fun h ↦ (by norm_num [f] : f (-1) ≠ f 1)
    ((singular_quadratic_ode_second_deriv_iff H.1 H.2).mp h)⟩

-- Matching coefficients give a second derivative, including the zero solution.
example (C : ℝ) : let f := fun x : ℝ ↦ C * x ^ 2
    (∀ x, x * deriv f x = 2 * f x) ∧ DifferentiableAt ℝ (deriv f) 0 := by
  let f := fun x : ℝ ↦ C * x ^ 2
  have H : Differentiable ℝ f ∧ ∀ x, x * deriv f x = 2 * f x := by
    apply (singular_quadratic_ode_iff_piecewise f).mpr
    intro x; norm_num [f]
  exact ⟨H.2, (singular_quadratic_ode_second_deriv_iff H.1 H.2).mpr (by norm_num [f])⟩
