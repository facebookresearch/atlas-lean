/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Classification.LogisticGradientFlow

/-!
# Tests for the gradient flow of the empirical logistic loss
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.MachineLearning.LogisticGradientFlow

open Real Matrix Set Cslib.MachineLearning.LogisticSVM Cslib.MachineLearning.LogisticGradientFlow

/-- One example `x₁ = 1` with label `y₁ = 1`: at `w = 0` the loss is `log 2`. -/
example : logisticNLL (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun i => (1 + (fun _ => (1 : ℝ)) i) / 2)
    (0 : EuclideanSpace ℝ (Fin 1)).ofLp = Real.log 2 := by
  rw [logisticNLL_eq_sum_log_one_add_exp_neg _ _ (fun _ => Or.inl rfl)]
  norm_num

/-- One example `x₁ = 1` with label `y₁ = 1`: at `w = 0` the gradient is `-x₁ / 2`. -/
example : gradient (fun w : EuclideanSpace ℝ (Fin 1) =>
      logisticNLL (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun i => (1 + (fun _ => (1 : ℝ)) i) / 2) w.ofLp)
      0 = -((1 / 2 : ℝ) • WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) 0)) := by
  rw [gradient_logisticNLL_eq_neg_sum _ _ (fun _ => Or.inl rfl)]
  norm_num

/-- The curvature `ℓ''(0) = 1/4` of the logistic loss is its largest value. -/
example : HasDerivAt (deriv fun z => Real.log (1 + Real.exp (-z))) (1 / 4) 0 := by
  have h := (hasDerivAt_deriv_log_one_add_exp_neg 0).1
  norm_num at h
  exact h

/-- The Hessian quadratic form is nonnegative. -/
example (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Fin 2 → ℝ) (w u : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ inner ℝ (fderiv ℝ (gradient fun w : EuclideanSpace ℝ (Fin 3) =>
      logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) w u) u :=
  (inner_fderiv_gradient_logisticNLL_bounds X y w u).1

/-- The gradient moves by at most `‖XᵀX‖ / 4` times the distance between two points. -/
example (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Fin 2 → ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    dist (gradient (fun w : EuclideanSpace ℝ (Fin 3) =>
        logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) v)
      (gradient (fun w : EuclideanSpace ℝ (Fin 3) =>
        logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) w) ≤
      ‖(toEuclideanLin (Xᵀ * X)).toContinuousLinearMap‖ / 4 * dist v w :=
  (lipschitzWith_gradient X y).dist_le_mul v w

/-- The flow starts at the initial vector and moves along the negative gradient. -/
example (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Fin 2 → ℝ) (w₀ : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (logisticGradientFlow X y w₀) (-gradient (fun w : EuclideanSpace ℝ (Fin 3) =>
      logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) w₀) 0 := by
  simpa [logisticGradientFlow_zero] using hasDerivAt_logisticGradientFlow X y w₀ 0

/-- With no examples the loss is constant, so the flow stays at its initial vector. -/
example (X : Matrix (Fin 0) (Fin 3) ℝ) (y : Fin 0 → ℝ) (w₀ : EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : 0 ≤ t) : logisticGradientFlow X y w₀ t = w₀ := by
  have hL : (fun w : EuclideanSpace ℝ (Fin 3) => logisticNLL X (fun i => (1 + y i) / 2) w.ofLp) =
      fun _ => 0 := by
    funext w
    simp [logisticNLL]
  refine (eq_logisticGradientFlow X y w₀ (fun _ => w₀) rfl (fun s _ => ?_) ht).symm
  rw [hL]
  simpa using hasDerivWithinAt_const s (Ici 0) w₀

/-- Halving the loss halves the speed: `t ↦ w(t / 2)` traces the same trajectory. -/
example (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Fin 2 → ℝ) (w₀ : EuclideanSpace ℝ (Fin 3)) :
    (fun t => logisticGradientFlow X y w₀ (1 / 2 * t)) '' Ici 0 =
      logisticGradientFlow X y w₀ '' Ici 0 :=
  (logisticGradientFlow_comp_mul X y w₀ (by norm_num : (0 : ℝ) < 1 / 2)).2.2.1

/-- The flow is continuously differentiable. -/
example (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Fin 2 → ℝ) (w₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1 (logisticGradientFlow X y w₀) :=
  contDiff_logisticGradientFlow X y w₀

end CSLibExtTest.MachineLearning.LogisticGradientFlow
