/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Tests for `MathlibExt.Analysis.ODE.LinearizedStabilityExistence`

The three results on one-dimensional examples: the square map agrees near `0` with a globally
Lipschitz map; `x' = -x` gets solutions and uniform exponential decay near `0`; and the Hurwitz
hypothesis is needed, since `x' = x` and `x' = 0` have solutions that do not decay.
-/

@[expose] public section

open Real MathlibExt.Analysis.ODE.LinearizedStability
open scoped Matrix

namespace MathlibExtTest.Analysis.ODE.LinearizedStabilityExistence

/-- **The negated identity on `ℝ¹` as a matrix.** The `1 × 1` matrix `(-1)`.

Source: test value chosen here. -/
noncomputable def negOne : Matrix (Fin 1) (Fin 1) ℝ := (-1 : ℝ) • 1

/-- **The matrix `(-1)` is Hurwitz.** Its only eigenvalue is `-1`.

Source: test fact, from Mathlib-level `Matrix.isHurwitz_smul_one`. -/
theorem negOne_isHurwitz : negOne.IsHurwitz := Matrix.isHurwitz_smul_one (by norm_num)

/-- **The derivative of negation is `(-1)`.** At every point of `ℝ¹`, the map `y ↦ -y` has
Fréchet derivative given by the matrix `negOne`.

Source: test fact, from Mathlib's `HasFDerivAt.neg` of the identity. -/
theorem hasFDerivAt_neg_negOne (x : Fin 1 → ℝ) :
    HasFDerivAt (fun y : Fin 1 → ℝ => -y)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' negOne)) x := by
  refine ((hasFDerivAt_id x).neg).congr_fderiv ?_
  ext v i
  simp [negOne]

-- The square map `y ↦ y * y`, which is not globally Lipschitz, agrees near `0` with a globally
-- Lipschitz map, so it is Lipschitz on a closed ball about `0`.
example : ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : NNReal,
    LipschitzOnWith K (fun y : Fin 1 → ℝ => y * y) (Metric.closedBall 0 ρ) := by
  obtain ⟨ρ, hρ, K, g, hg, heq⟩ := exists_lipschitzWith_eqOn_closedBall
    (f := fun y : Fin 1 → ℝ => y * y) (xstar := 0) (by fun_prop)
  refine ⟨ρ, hρ, K, fun y hy z hz => ?_⟩
  rw [heq hy, heq hz]
  exact hg y z

-- `x' = -x`: solutions exist from every state near `0`, and all of them decay exponentially.
example : ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x₀ : Fin 1 → ℝ, ‖x₀ - 0‖ < δ →
    (∃ x : ℝ → Fin 1 → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (-x t) t) ∧
    ∀ x : ℝ → Fin 1 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (-x t) t) → x 0 = x₀ →
      ∀ t, 0 ≤ t → ‖x t - 0‖ ≤ C * exp (-(α * t)) * ‖x₀ - 0‖ :=
  exists_solution_and_decay_of_contDiffAt (f := fun y => -y) neg_zero
    (hasFDerivAt_neg_negOne 0) negOne_isHurwitz (by fun_prop)

-- Without the Hurwitz hypothesis the decay fails: `x' = x` has the growing solutions `eᵗ x₀`.
example : ¬ ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x₀ : Fin 1 → ℝ, ‖x₀‖ < δ →
    ∀ x : ℝ → Fin 1 → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (x t) t) → x 0 = x₀ →
      ∀ t, 0 ≤ t → ‖x t‖ ≤ C * exp (-(α * t)) * ‖x₀‖ := by
  rintro ⟨δ, C, α, hδ, hC, hα, h⟩
  set x₀ : Fin 1 → ℝ := fun _ => δ / 2
  have hx₀ : ‖x₀‖ = δ / 2 := by
    simp [x₀, Real.norm_of_nonneg (by linarith : 0 ≤ δ / 2)]
  have hsol : ∀ t, 0 ≤ t → HasDerivAt (fun s => exp s • x₀) (exp t • x₀) t :=
    fun t _ => (hasDerivAt_exp t).smul_const x₀
  have ht : 0 ≤ log (C + 1) := log_nonneg (by linarith)
  have hb := h x₀ (by rw [hx₀]; linarith) (fun s => exp s • x₀) hsol (by simp) _ ht
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, exp_log (by linarith), hx₀] at hb
  have he : exp (-(α * log (C + 1))) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have h2 : C * exp (-(α * log (C + 1))) * (δ / 2) ≤ C * (δ / 2) := by
    have := mul_le_mul_of_nonneg_left he hC.le
    nlinarith
  nlinarith

-- `x' = A x` with the Hurwitz matrix `A = (-1)`: uniform exponential decay of all solutions.
example : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : ℝ → Fin 1 → ℝ,
    (∀ t, 0 ≤ t → HasDerivAt x (negOne *ᵥ x t) t) → ∀ t, 0 ≤ t →
      ‖x t‖ ≤ C * exp (-(α * t)) * ‖x 0‖ :=
  linear_globalSolution_decay negOne_isHurwitz

-- For `A = 0`, which is not Hurwitz, the constant solutions do not decay.
example : ¬ ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : ℝ → Fin 1 → ℝ,
    (∀ t, 0 ≤ t → HasDerivAt x ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x t) t) → ∀ t, 0 ≤ t →
      ‖x t‖ ≤ C * exp (-(α * t)) * ‖x 0‖ := by
  rintro ⟨C, α, hC, hα, h⟩
  have hb := h (fun _ => fun _ => 1) (fun t _ => by
    simpa [Matrix.zero_mulVec] using hasDerivAt_const t (fun _ : Fin 1 => (1 : ℝ)))
    (C / α) (by positivity)
  have hn : ‖(fun _ : Fin 1 => (1 : ℝ))‖ = 1 := by simp
  rw [hn, mul_one] at hb
  have h1 := add_one_le_exp (α * (C / α))
  have h2 : α * (C / α) = C := by field_simp
  rw [h2] at h1
  have h3 : C * exp (-C) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos C)]
    linarith
  rw [h2] at hb
  linarith

end MathlibExtTest.Analysis.ODE.LinearizedStabilityExistence
