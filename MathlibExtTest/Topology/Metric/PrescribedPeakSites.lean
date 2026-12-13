/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Metric.PrescribedPeakSites
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.NormNum

open Set Filter Metric MathlibExt.PeakSites
open scoped Topology NNReal

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.10(a), p. 233. At the distinct
-- reciprocal sites in [0,1], even continuous functions can peak while converging pointwise to zero.
example : let u (n : ℕ) := 1 / ((n : ℝ) + 1)
    ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n, u n ∈ Icc (0 : ℝ) 1 ∧ f n (u n) = 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  dsimp only
  have inj : Function.Injective (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    intro m n e; simp only [one_div, inv_inj, add_left_inj] at e; exact_mod_cast e
  obtain ⟨f, hL, _, hp, hz⟩ := exists_peaks_of_injective_tendsto inj
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨f, fun n ↦ (hL n).choose_spec.continuous, fun n ↦ ⟨⟨by positivity, ?_⟩, hp n⟩,
    fun x _ ↦ tendsto_const_nhds.congr' ((hz x).mono fun _ h ↦ h.symm)⟩
  apply div_le_one_of_le₀ <;> linarith [Nat.cast_nonneg (α := ℝ) n]

-- Even allowing variable slopes cannot rescue infinitely many peaks at a single site.
example : ¬∃ f : ℕ → ℝ → ℝ, (∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n)) ∧
    (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧ (∀ n, f n 0 = 1) ∧ ∀ x, ∀ᶠ n in atTop, f n x = 0 := by
  intro h
  have H := ((exists_lipschitz_peaks_iff (fun _ ↦ (0 : ℝ))).mp h).1 0
  exact infinite_univ (α := ℕ) (by simpa using H)

-- A dense sequence of real sites fails for a different reason: its range is meagre, not Gδ.
example (u : ℕ → ℝ) (hu : DenseRange u) : ¬∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧
    (∀ n, f n (u n) = 1) ∧ ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  intro h
  apply not_isMeagre_of_isGδ_of_dense ((exists_continuous_peaks_iff u).mp h).2 hu
  rw [range_eq_iUnion]; apply isMeagre_iUnion; intro n
  exact (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton (u n))).isMeagre

-- The natural numbers as sites in the discrete metric space of naturals admit continuous peaks.
example : ∃ f : ℕ → ℕ → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n, f n n = 1) ∧
    ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  apply (exists_continuous_peaks_iff id).mpr
  exact ⟨fun x ↦ finite_singleton x, by simp⟩

-- A sequence escaping to +∞ in integer steps even admits unit-slope peaks on the real line.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n, LipschitzWith 1 (f n)) ∧ (∀ n, f n n = 1) ∧
    ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  apply (exists_fixed_slope_peaks_iff (fun n : ℕ ↦ (n : ℝ)) 1).mpr
  intro x ε hε
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (x+1)] with n hn
  rw [Real.dist_eq, abs_of_neg (by linarith : x - n < 0)]; simp only [NNReal.coe_one, one_mul]
  linarith

-- In contrast, fixed unit slope rules out peaks at the reciprocal sites tending to zero.
example : ¬∃ f : ℕ → ℝ → ℝ, (∀ n, LipschitzWith 1 (f n)) ∧
    (∀ n, f n (1 / ((n : ℝ) + 1)) = 1) ∧ ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  intro h
  have H := (exists_fixed_slope_peaks_iff _ 1).mp h 0 (1/2) (by norm_num)
  have S := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨n, hn, hs⟩ := (H.and S).exists
  simp only [Real.dist_eq, zero_sub, abs_neg, NNReal.coe_one, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))] at hn
  linarith
