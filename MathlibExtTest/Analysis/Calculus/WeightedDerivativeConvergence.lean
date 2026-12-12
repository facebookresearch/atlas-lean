/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.WeightedDerivativeConvergence
import Mathlib.Analysis.Complex.Basic

open Set Filter MeasureTheory
open scoped Topology

-- The reciprocal-linear weight reaches the threshold on the whole line.
example (f : ℕ → ℝ → ℝ) (hd : ∀ n, Differentiable ℝ (f n))
    (h0 : Tendsto (fun n ↦ f n 0) atTop (𝓝 0))
    (hu : TendstoUniformly (fun n x ↦ deriv (f n) x) (fun _ ↦ 0) atTop) :
    TendstoUniformly (fun n x ↦ (1 + |x|)⁻¹ * f n x) (fun _ ↦ 0) atTop := by
  apply (Real.weighted_uniform_zero_of_deriv_iff _).mp _ f hd h0 hu
  refine ⟨1, fun x ↦ ?_⟩
  rw [abs_of_pos (inv_pos.mpr (by positivity)), inv_mul_cancel₀ (by positivity)]

-- Without any decay in the weight, some sequence violates the conclusion.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n, Differentiable ℝ (f n)) ∧
    Tendsto (fun n ↦ f n 0) atTop (𝓝 0) ∧
    TendstoUniformly (fun n x ↦ deriv (f n) x) (fun _ ↦ 0) atTop ∧
    ¬TendstoUniformly f (fun _ ↦ 0) atTop := by
  by_contra! h
  obtain ⟨K, hK⟩ := (Real.weighted_uniform_zero_of_deriv_iff (fun _ ↦ 1)).mpr
    (fun f hd h0 hu ↦ by simpa using h f hd h0 hu)
  have H := hK (|K| + 1)
  rw [abs_of_pos (by positivity : 0 < |K| + 1)] at H
  simp only [abs_one, one_mul] at H
  linarith [le_abs_self K]

-- The unweighted conclusion on every bounded interval, including its endpoints when present.
example {s : Set ℝ} (hs : Convex ℝ s) (hb : Bornology.IsBounded s) {c : ℝ} (hc : c ∈ s)
    {f f' : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {v : ℂ}
    (hd : ∀ n x, x ∈ s → HasDerivWithinAt (f n) (f' n x) s x)
    (hcont : ∀ n, ContinuousOn (f' n) s) (hu : TendstoUniformlyOn f' g atTop s)
    (h0 : Tendsto (fun n ↦ f n c) atTop (𝓝 v)) :
    ∃ F : ℝ → ℂ, ContinuousOn g s ∧ (∀ x ∈ s, HasDerivWithinAt F (g x) s x) ∧
      TendstoUniformlyOn f F atTop s := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall c
  have hw : ∃ K : ℝ, ∀ x ∈ s, |(1 : ℝ)| * (1 + |x - c|) ≤ K := by
    refine ⟨1 + R, fun x hx ↦ ?_⟩
    simpa [Real.dist_eq] using add_le_add_right (Metric.mem_closedBall.mp (hR hx)) 1
  obtain ⟨hg, hF, hlim⟩ := Real.weighted_uniform_limit_of_deriv hs hc (w := fun _ ↦ 1)
    hw hd hcont hu h0
  refine ⟨_, hg, hF, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) ε hε] with n hn
  intro x hx
  simpa only [one_smul, dist_zero_left, ← dist_eq_norm, dist_comm] using hn x hx
