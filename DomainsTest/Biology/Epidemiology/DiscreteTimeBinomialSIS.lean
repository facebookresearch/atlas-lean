/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DiscreteTimeBinomialSIS

/-!
# Tests for the discrete-time binomial SIS model

Witnesses for the declarations of `Domains.Biology.Epidemiology.DiscreteTimeBinomialSIS` with
the parameters `μ = 1/10`, `γ = 1`, `β = 2`:

* the parameters are in their ranges, `F 0 = 0` and `F 1 = e^{-11/10}`, `α > 1` and so `R₀ > 1`;
* for a population of size `N = 1` the substochastic matrix is `(e^{-11/10})`, with the
  quasi-stationary pair `(e^{-11/10}, (1))`;
* for `N = 2` the probability of going from `1` to `2` infected is
  `e^{-11/10} · e^{-1/10} (1 - e^{-1})`.
-/

open Real Domains.Biology.Epidemiology.DiscreteTimeBinomialSIS

namespace DomainsTest.Biology.Epidemiology.DiscreteTimeBinomialSIS

/-- The parameters `μ = 1/10`, `γ = 1`, `β = 2`. -/
noncomputable def params : Params := ⟨1 / 10, 1, 2⟩

theorem isValid : params.IsValid where
  μ_pos := by norm_num [params]
  γ_pos := one_pos
  β_pos := two_pos

example : params.F 0 = 0 := by
  simp [Params.F]

example : params.F 1 = exp (-(11 / 10)) := by
  simp [Params.F, params]
  norm_num

example : 1 < params.α := by
  have h1 : (9 / 10 : ℝ) ≤ exp (-(1 / 10)) := by
    have := Real.add_one_le_exp (-(1 / 10) : ℝ)
    linarith
  have h2 : 0 < exp (-(1 / 10) - 1 : ℝ) := exp_pos _
  unfold Params.α params
  simp only
  nlinarith

example : 1 < params.R₀ := (Params.one_lt_α_iff isValid).1 (by
  have h1 : (9 / 10 : ℝ) ≤ exp (-(1 / 10)) := by
    have := Real.add_one_le_exp (-(1 / 10) : ℝ)
    linarith
  have h2 : 0 < exp (-(1 / 10) - 1 : ℝ) := exp_pos _
  unfold Params.α params
  simp only
  nlinarith)

example : params.substochastic 1 0 0 = exp (-(11 / 10)) := by
  simp [Params.substochastic, Params.transitionProb, Finset.sum_range_succ, params,
    bernsteinPolynomial]
  norm_num

example : params.IsQuasiStationary 1 (exp (-(11 / 10))) ![1] := by
  refine ⟨exp_pos _, fun a => by simp, by simp, ?_⟩
  ext b
  fin_cases b
  simp [Matrix.vecMul, dotProduct, Params.substochastic, Params.transitionProb,
    Finset.sum_range_succ, params, bernsteinPolynomial]
  norm_num

example : params.substochastic 2 0 1 = exp (-(11 / 10)) * (exp (-(1 / 10)) * (1 - exp (-1))) := by
  simp [Params.substochastic, Params.transitionProb, Finset.sum_range_succ, params,
    bernsteinPolynomial]
  norm_num

end DomainsTest.Biology.Epidemiology.DiscreteTimeBinomialSIS
