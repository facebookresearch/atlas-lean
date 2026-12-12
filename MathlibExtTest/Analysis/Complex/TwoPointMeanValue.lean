/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.TwoPointMeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Complex MeasureTheory MathlibExt.ComplexMeans
open scoped Real

-- The two directions give a chord for any probability barycenter and put every chord in the hull.
example {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Set ℂ} (hc : IsCompact S) (hs : IsConnected S) {g : X → ℂ} (hg : Integrable g μ)
    (hmem : ∀ᵐ t ∂μ, g t ∈ S) : ∃ u ∈ S, ∃ v ∈ S, (∫ t, g t ∂μ) ∈ segment ℝ u v := by
  apply (mem_closedConvexHull_iff_mem_chord hc hs _).mp
  exact convex_closedConvexHull.integral_mem isClosed_closedConvexHull
    (hmem.mono fun _ h ↦ subset_closedConvexHull h) hg

example {S : Set ℂ} (hc : IsCompact S) (hs : IsConnected S) {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S) :
    midpoint ℝ u v ∈ closedConvexHull ℝ S := by
  exact (mem_closedConvexHull_iff_mem_chord hc hs _).mpr
    ⟨u, hu, v, hv, midpoint_mem_segment _ _⟩

-- A normalized integral is a convex combination with two nonnegative weights summing to one.
example {f : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r + s = 1 ∧
      r • f x + s • f y = (b - a)⁻¹ • (∫ t in a..b, f t) := by
  obtain ⟨x, hx, y, hy, h⟩ := interval_average_mem_chord hab hf
  exact ⟨x, hx, y, hy, h⟩

-- Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.9, p. 143: one value need not
-- equal the average. For the unit circle, two distinct values do give a chord through it.
example : ∃ f : ℝ → ℂ, Continuous f ∧ (∫ t in (0 : ℝ)..1, f t) = 0 ∧
    (∀ t, f t ≠ 0) ∧ ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1,
      f x ≠ f y ∧ (0 : ℂ) ∈ segment ℝ (f x) (f y) := by
  let c : ℂ := 2 * Real.pi * I
  let f (t : ℝ) := Complex.exp (c * (t : ℂ))
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hz : (∫ t in (0 : ℝ)..1, f t) = 0 := by
    change (∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ))) = 0
    rw [integral_exp_mul_complex hc]; simp [c]
  obtain ⟨x, hx, y, hy, h⟩ := interval_average_mem_chord (zero_lt_one : (0 : ℝ) < 1) hf.continuousOn
  have hseg : (0 : ℂ) ∈ segment ℝ (f x) (f y) := by simpa only [hz, smul_zero] using h
  refine ⟨f, hf, hz, fun t ↦ Complex.exp_ne_zero _, x, hx, y, hy, ?_, hseg⟩
  intro heq
  rw [heq, segment_same, mem_singleton_iff] at hseg
  exact Complex.exp_ne_zero _ hseg.symm
