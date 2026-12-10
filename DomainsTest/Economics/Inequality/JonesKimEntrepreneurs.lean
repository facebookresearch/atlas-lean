/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Inequality.JonesKimEntrepreneurs
import Mathlib.Tactic

/-!
# Tests for entrepreneurs with geometric Brownian productivity

A model with `ρ = β = 1`, `τ = 0`, `φ = 4`, `σ = √2`, `δ = 0`, `δ̄ = 2`, `x₀ = 1`, `ψ = 1` and
`V^w = 0`:

* with the effort `e = 1/2`, the drift is `μ̃ = 4 · 1/2 - 1 = 1` and the Pareto exponent is
  `ξ* = -1/2 + √(1/4 + 2) = 1`: the density `x⁻²` on `(1, ∞)` is stationary, with tail `1 / y`
  and power-law inequality `1`;
* twice that density has total mass `2` and is not a stationary density;
* `V = 0` does not solve the Hamilton–Jacobi–Bellman equation: at `x = exp 1` and zero effort the
  bracket is `1`, more than `ρ V = 0`.
-/

namespace DomainsTest.Economics.Inequality.JonesKimEntrepreneurs

open MeasureTheory Set ProbabilityTheory
open Domains.Economics.Inequality.JonesKim

-- The model of the tests.
noncomputable def model : Entrepreneurs where
  ρ := 1
  β := 1
  τ := 0
  φ := 4
  σ := Real.sqrt 2
  δ := 0
  δbar := 2
  x₀ := 1
  ψ := fun _ => 1
  Vw := fun _ => 0
  ρ_pos := one_pos
  β_pos := one_pos
  τ_nonneg := le_rfl
  τ_lt_one := one_pos
  φ_pos := by norm_num
  σ_pos := by positivity
  δ_nonneg := le_rfl
  δbar_pos := two_pos
  x₀_pos := one_pos
  ψ_pos := fun _ => one_pos

theorem model_σ_sq : model.σ ^ 2 = 2 := Real.sq_sqrt (by norm_num)

-- The drift of the logarithm of human capital with the effort `1/2` is `1`.
theorem model_logDrift : model.logDrift (1 / 2) = 1 := by
  rw [Entrepreneurs.logDrift, model_σ_sq]
  norm_num [model]

-- The Pareto exponent with the effort `1/2` is `1`.
theorem model_paretoExponent : model.paretoExponent (1 / 2) = 1 := by
  have h4 : model.σ ^ 4 = 4 := by
    rw [show model.σ ^ 4 = (model.σ ^ 2) ^ 2 by ring, model_σ_sq]
    norm_num
  have hsq : Real.sqrt (9 / 4) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [Entrepreneurs.paretoExponent, model_logDrift, h4, model_σ_sq,
    show (1 : ℝ) ^ 2 / 4 + 2 * model.δbar / 2 = 9 / 4 by norm_num [model], hsq]
  norm_num

-- The density `x⁻²` on `(1, ∞)` is stationary, with tail `1 / y` and power-law inequality `1`.
example : model.IsStationaryDensity (1 / 2) (paretoPDFReal 1 1) ∧
    (∀ y, 1 ≤ y → ∫ x in Ioi y, paretoPDFReal 1 1 x = 1 / y) ∧
    model.IsPowerLawInequality (paretoPDFReal 1 1) 1 := by
  obtain ⟨-, hstat, htail, hpow⟩ := model.paretoPDFReal_isStationaryDensity (1 / 2)
  have hx₀ : model.x₀ = 1 := rfl
  rw [model_paretoExponent, hx₀] at hstat htail hpow
  refine ⟨hstat, fun y hy => ?_, by simpa using hpow⟩
  rw [htail y hy, div_one, Real.rpow_neg_one, one_div]

-- Twice the density has total mass `2`, so it is not a stationary density.
example : ¬ model.IsStationaryDensity (1 / 2) fun x => 2 * paretoPDFReal 1 1 x := by
  rintro ⟨-, -, -, hmass, -⟩
  have h1 : ∫ x in Ioi (1 : ℝ), paretoPDFReal 1 1 x = 1 := by
    rw [integral_Ioi_paretoPDFReal one_pos one_pos le_rfl]
    norm_num
  rw [integral_const_mul] at hmass
  change 2 * ∫ x in Ioi (1 : ℝ), paretoPDFReal 1 1 x = 1 at hmass
  rw [h1] at hmass
  norm_num at hmass

-- `V = 0` does not solve the Hamilton–Jacobi–Bellman equation.
example : ¬ model.IsHJBSolution fun _ _ => 0 := by
  intro h
  obtain ⟨-, -, -, -, hle⟩ := h (Real.exp 1) (Real.exp_pos 1) 0
  have hmem : (0 : ℝ) ∈ Ico 0 model.Ω := ⟨le_rfl, by norm_num [Entrepreneurs.Ω, model]⟩
  have := hle ⟨0, hmem, rfl⟩
  simp [model, Entrepreneurs.Ω] at this
  linarith

end DomainsTest.Economics.Inequality.JonesKimEntrepreneurs
