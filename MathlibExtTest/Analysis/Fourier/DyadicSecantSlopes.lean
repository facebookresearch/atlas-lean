/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.DyadicSecantSlopes
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.NormNum

open Set Filter Finset MathlibExt.DyadicSecants
open scoped Topology NNReal

-- At the negative step -1/8 the comparison uses the first three orbit values.
example {F g d : ℝ → ℝ} (x : ℝ) (hB : ∀ z, |F z| ≤ 2)
    (hF : ∀ z, F z = g z + F (2*z)/2) (hg : ∀ z, HasDerivAt g (d z) z)
    (hd : LipschitzWith 1 d) :
    |(F (x - 1/8) - F x) / (-1/8) - ∑ k ∈ range 3, d (2^k*x)| ≤ 9 := by
  simpa only [sub_eq_add_neg, neg_div] using
    (show |(F (x + -(1/8)) - F x) / -(1/8) - ∑ k ∈ range 3, d (2^k*x)| ≤ 9 by
      have H := secant_orbit_sum_bound hB hF hg hd x (-(1/8)) 3 (by norm_num) (by norm_num)
      norm_num at H ⊢; exact H)

-- The forward implication rules out an upward infinite slope for any bounded solution with
-- zero forcing: all orbit sums vanish.
example {F : ℝ → ℝ} {B : ℝ} (hB : ∀ z, |F z| ≤ B) (hF : ∀ z, F z = F (2*z)/2) (x : ℝ) :
    ¬Tendsto (fun h ↦ (F (x+h) - F x)/h) (𝓝[≠] 0) atTop := by
  intro H
  have e := (secant_tendsto_atTop_iff (g := fun _ ↦ 0) (d := fun _ ↦ 0) hB
    (fun z ↦ by simpa using hF z) (fun z ↦ hasDerivAt_const z 0) (LipschitzWith.const 0) x).mp H
  simp only [sum_const_zero] at e
  exact not_tendsto_atTop_of_tendsto_nhds (a := (0 : ℝ)) tendsto_const_nhds e

-- An orbit on which the forcing derivative stays one gives an upward infinite two-sided slope.
example {F g d : ℝ → ℝ} {B : ℝ} {K : ℝ≥0} (hB : ∀ z, |F z| ≤ B)
    (hF : ∀ z, F z = g z + F (2*z)/2) (hg : ∀ z, HasDerivAt g (d z) z)
    (hd : LipschitzWith K d) (x : ℝ) (hx : ∀ k : ℕ, d (2^k*x) = 1) :
    Tendsto (fun h ↦ (F (x+h) - F x)/h) (𝓝[≠] 0) atTop := by
  apply (secant_tendsto_atTop_iff hB hF hg hd x).mpr
  simpa [hx] using (tendsto_natCast_atTop_atTop (R := ℝ))

-- The series from Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.4(b), p. 152.
-- This tests the sum at π/3 and zero, not the exercise's claim about derivatives of partial sums.
example : let S (x : ℝ) := ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * Real.sin (2 ^ (k + 1) * x)
    ¬ DifferentiableAt ℝ S (Real.pi / 3) ∧ ¬ DifferentiableAt ℝ S 0 := by
  let S (x : ℝ) := ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * Real.sin (2 ^ (k + 1) * x)
  change ¬ DifferentiableAt ℝ S (Real.pi / 3) ∧ ¬ DifferentiableAt ℝ S 0
  obtain ⟨H₀, H₁⟩ := dyadic_sine_opposite_infinite_slopes
  change Tendsto (fun h ↦ (S h - S 0)/h) (𝓝[≠] 0) atTop at H₀
  change Tendsto (fun h ↦ (S (Real.pi/3+h) - S (Real.pi/3))/h) (𝓝[≠] 0) atBot at H₁
  constructor
  · intro hx
    apply not_tendsto_atBot_of_tendsto_nhds (a := deriv S (Real.pi / 3)) ?_ H₁
    simpa only [smul_eq_mul, div_eq_inv_mul] using hx.hasDerivAt.tendsto_slope_zero
  · intro hx
    apply not_tendsto_atTop_of_tendsto_nhds (a := deriv S 0) ?_ H₀
    simpa only [smul_eq_mul, div_eq_inv_mul, zero_add] using hx.hasDerivAt.tendsto_slope_zero
