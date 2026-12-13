/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.DiluteDensityLimits
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory ProbabilityTheory Filter Set Real MathlibExt.DiluteDensity
open scoped Topology NNReal ENNReal

private noncomputable def spread (n : ℕ) := cauchyPDFReal 0 ((n : ℝ≥0)+1)

private lemma dilute_spread : IsDilute volume spread := by
  refine ⟨fun n x ↦ (cauchyPDF_pos 0 (by positivity) x).le,
    fun n ↦ integral_cauchyPDFReal_eq_one 0 (by positivity), ?_⟩
  rw [Metric.tendstoUniformly_iff]; intro ε he
  have T := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul π⁻¹
  rw [mul_zero] at T
  filter_upwards [T.eventually_lt_const he] with n hn x
  rw [Pi.zero_apply, dist_zero_left]; unfold spread
  rw [Real.norm_of_nonneg (cauchyPDF_pos 0 (by positivity) x).le, cauchyPDFReal_def']; push_cast
  have fac : (1+(x/((n:ℝ)+1))^2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  simp only [sub_zero]; rw [one_div] at hn
  exact (mul_le_of_le_one_right (by positivity) fac).trans_lt hn

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.22, p. 245: these continuous densities
-- tend uniformly to zero with improper integral one. The vanishing mass of [-1,1] is additional.
example : (∀ n, Continuous (spread n)) ∧ TendstoUniformly spread 0 atTop ∧
    (∀ n, Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, spread n x) (atBot ×ˢ atTop) (𝓝 1)) ∧
    Tendsto (fun n ↦ ∫ x in Icc (-1 : ℝ) 1, spread n x) atTop (𝓝 0) := by
  refine ⟨?_, dilute_spread.2.2, ?_, (finite_iff_mass_vanishes measurableSet_Icc).mp
    (measure_Icc_lt_top) spread dilute_spread⟩
  · intro n; change Continuous (fun x : ℝ ↦ π⁻¹*((n:ℝ)+1)*((x-0)^2+((n:ℝ)+1)^2)⁻¹)
    have den (x : ℝ) : (x-0)^2 + ((n:ℝ)+1)^2 ≠ 0 := by positivity
    fun_prop (disch := exact den _)
  · intro n
    have H := intervalIntegral_tendsto_integral (integrable_cauchyPDFReal 0 (γ := (n:ℝ≥0)+1))
      tendsto_fst tendsto_snd
    simpa only [spread, integral_cauchyPDFReal_eq_one _ (by positivity : (n:ℝ≥0)+1 ≠ 0)] using H

-- The positive half-line cannot lose all its mass for every dilute sequence.
example : ¬ ∀ ρ : ℕ → ℝ → ℝ, IsDilute volume ρ →
    Tendsto (fun n ↦ ∫ x in Ici (0:ℝ), ρ n x) atTop (𝓝 0) := by
  intro h; have H := (finite_iff_mass_vanishes measurableSet_Ici).mpr h
  simp only [Real.volume_Ici, lt_self_iff_false] at H

private noncomputable def flag (s : Set ℝ) := s.indicator (fun _ ↦ (1 : ℝ))

private lemma flag_bound (s : Set ℝ) (x : ℝ) : |flag s x| ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [flag,hx]

private lemma flag_meas {s : Set ℝ} (hs : MeasurableSet s) : Measurable (flag s) :=
  measurable_const.indicator hs

private lemma interval_limit : Tendsto (flag (Icc (0:ℝ) 1)) volume.cofinite (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(Measure.compl_mem_cofinite.mpr measure_Icc_lt_top :
    (Icc (0:ℝ) 1)ᶜ ∈ volume.cofinite)] with x hx
  exact (indicator_of_notMem hx _).symm

-- The interval indicator has zero limiting average under every dilute sequence.
example (ρ : ℕ → ℝ → ℝ) (h : IsDilute volume ρ) :
    Tendsto (fun n ↦ ∫ x, flag (Icc (0:ℝ) 1) x * ρ n x) atTop (𝓝 0) :=
  (cofinite_limit_iff (flag_meas measurableSet_Icc) (flag_bound _) 0).mp interval_limit ρ h

-- For the half-line indicator, an upper testing threshold of zero fails in both formulations.
example : ¬ ∀ ρ : ℕ → ℝ → ℝ, IsDilute volume ρ → ∀ b > (0:ℝ),
    ∀ᶠ n in atTop, (∫ x, flag (Ici (0:ℝ)) x * ρ n x) < b := by
  intro h
  have H := (upper_test_iff (flag_meas measurableSet_Ici) (flag_bound _) 0).mpr h 1 zero_lt_one
  have eq : {x | 1 ≤ flag (Ici (0:ℝ)) x} = Ici 0 := by
    ext x; by_cases hx : x ∈ Ici (0:ℝ) <;> simp [flag,hx]
  rw [eq, Real.volume_Ici] at H; exact H.false

-- Conversely a universal mean limit for the half-line indicator cannot be zero.
example : ¬ ∀ ρ : ℕ → ℝ → ℝ, IsDilute volume ρ →
    Tendsto (fun n ↦ ∫ x, flag (Ici (0:ℝ)) x * ρ n x) atTop (𝓝 0) := by
  intro h
  have H := (cofinite_limit_iff (flag_meas measurableSet_Ici) (flag_bound _) 0).mpr h
  have small := H.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  change {x | flag (Ici (0:ℝ)) x < 1} ∈ volume.cofinite at small
  have eq : {x | flag (Ici (0:ℝ)) x < 1}ᶜ = Ici 0 := by
    ext x; by_cases hx : x ∈ Ici (0:ℝ) <;> simp [flag,hx]
  rw [Measure.mem_cofinite, eq, Real.volume_Ici] at small; exact small.false

-- Every fixed positive threshold eventually bounds the averages of the interval indicator.
example (ρ : ℕ → ℝ → ℝ) (h : IsDilute volume ρ) : ∀ᶠ n in atTop,
    (∫ x, flag (Icc (0:ℝ) 1) x * ρ n x) < 1/10 := by
  refine (upper_test_iff (flag_meas measurableSet_Icc) (flag_bound _) 0).mp ?_ ρ h _ (by norm_num)
  intro b hb
  refine (measure_mono (t := Icc (0:ℝ) 1) ?_).trans_lt measure_Icc_lt_top
  intro x hx; by_contra H
  have hz : flag (Icc (0:ℝ) 1) x = 0 := indicator_of_notMem H _
  exact hb.not_ge (hz ▸ (show b ≤ flag (Icc (0:ℝ) 1) x from hx))
