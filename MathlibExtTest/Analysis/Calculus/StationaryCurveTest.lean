/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.StationaryCurveTest
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter Metric Set StationaryCurveTest
open scoped Topology

-- Jiří Lebl, Basic Analysis II, v6.3, §8.3, Exercise 8.3.1, p. 43, https://www.jirka.org/ra/.
-- The common velocity need not vanish; differentiability is needed only at the base points.
example {n : ℕ} {f : (Fin n → ℝ) → ℝ} {γ α : ℝ → Fin n → ℝ}
    (hγ : DifferentiableAt ℝ γ 0) (hα : DifferentiableAt ℝ α 0)
    (hp : γ 0 = α 0) (hv : deriv γ 0 = deriv α 0) (hf : DifferentiableAt ℝ f (γ 0)) :
    deriv (f ∘ γ) 0 = deriv (f ∘ α) 0 := by
  have hf' : DifferentiableAt ℝ f (α 0) := hp ▸ hf
  rw [(hf.hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt).deriv,
    (hf'.hasFDerivAt.comp_hasDerivAt 0 hα.hasDerivAt).deriv, hp, hv]

-- Dyadic displacements divided by their sampling times form a summable geometric series.
example : ∃ γ : ℝ → ℝ, ContDiff ℝ 1 γ ∧ (∀ s ≤ 0, γ s = 0) ∧ HasDerivAt γ 0 0 ∧
    ∀ n : ℕ, γ ((1 / 4 : ℝ) ^ n) = (1 / 8 : ℝ) ^ n := by
  apply interpolate 0 (fun n => (1 / 8 : ℝ) ^ n) (fun n => (1 / 4 : ℝ) ^ n)
  · intro n; positivity
  · intro n; rw [pow_succ]; linarith
  · have h8 : (0 : ℝ) ≤ 1 / 8 := by norm_num
    simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h8 _),
      ← div_pow, show (1 / 8 : ℝ) / (1 / 4) = 1 / 2 by norm_num] using summable_geometric_two

-- A bound need only compare with the base point. Even a sign choice depending arbitrarily
-- on the input, with no regularity required of S, passes every stationary test.
example (S : Set ℝ) [DecidablePred (· ∈ S)] (γ : ℝ → ℝ) (hg : ContDiff ℝ 1 γ)
    (hr : ∀ t ≤ 0, γ t = 0) : DifferentiableAt ℝ ((fun x => if x ∈ S then x else -x) ∘ γ) 0 := by
  apply (bound_iff _ 0).mp _ γ hg hr
  refine ⟨1, zero_lt_one, .of_forall fun x => ?_⟩; split_ifs <;> simp

-- sqrt is continuous at the origin but has no pointwise Lipschitz bound there. The criterion
-- gives a C¹ curve constant at nonpositive times whose composite is not differentiable at zero.
example : ∃ γ : ℝ → ℝ, ContDiff ℝ 1 γ ∧ (∀ t ≤ 0, γ t = 0) ∧
    ¬ DifferentiableAt ℝ (Real.sqrt ∘ γ) 0 := by
  by_contra! h
  obtain ⟨C, hC, hb⟩ := (bound_iff Real.sqrt 0).mpr h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hb
  let u := min (min (r / 2) (1 / 2)) (1 / (2 * C))
  have hu : 0 < u := lt_min (lt_min (half_pos hr) (by norm_num)) (by positivity)
  have hhalf : u ≤ 1 / 2 := (min_le_left ..).trans (min_le_right ..)
  have hur : u ≤ r / 2 := (min_le_left ..).trans (min_le_left ..)
  have hCu : C * u ≤ 1 / 2 := by
    have H : u ≤ 1 / (2 * C) := min_le_right ..
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * C)).mp H]
  have hdist : dist (u ^ 2) 0 < r := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
    nlinarith [mul_le_mul_of_nonneg_left hhalf hu.le]
  have H := hball hdist
  rw [Real.sqrt_sq hu.le, Real.sqrt_zero, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hu,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)] at H
  nlinarith [mul_le_mul_of_nonneg_right hCu hu.le]
