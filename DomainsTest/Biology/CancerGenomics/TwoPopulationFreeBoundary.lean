/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TwoPopulationFreeBoundary
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Tests for the two-population free-boundary model

The assumptions of the existence and travelling-wave theorems hold for Hooke's law
`F_l(r) = (1 / ρ_l^eq - r)₊` with `ρ_A^eq = ρ_B^eq = 1`, `η_A = η_B = 1`, `ρ^M = 2`, `s₀ = 0` and
the growth rate `G(ρ) = exp (-1 / (2 - ρ))` for `ρ < 2` and `0` otherwise, and the initial data
`ρ_A⁰ = ρ_B⁰ = 1` are admissible, so that the hypotheses of the statements are satisfiable.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Domains.Biology.CancerGenomics.TwoPopulationFreeBoundary

namespace DomainsTest.Biology.CancerGenomics.TwoPopulationFreeBoundary

/-- Hooke's force `F(r) = (1 - r)₊` of the inter-cell distance. -/
noncomputable def hooke (r : ℝ) : ℝ := max (1 - r) 0

/-- The growth rate `G(ρ) = exp (-1 / (2 - ρ))` for `ρ < 2`, and `0` otherwise. -/
noncomputable def growth (ρ : ℝ) : ℝ := expNegInvGlue (2 - ρ)

theorem hooke_of_lt {r : ℝ} (h : r < 1) : hooke r = 1 - r := by
  unfold hooke
  exact max_eq_left (by linarith)

theorem hooke_of_ge {r : ℝ} (h : 1 ≤ r) : hooke r = 0 := by
  unfold hooke
  exact max_eq_right (by linarith)

theorem deriv_hooke_of_lt {r : ℝ} (h : r < 1) : deriv hooke r = -1 := by
  have : hooke =ᶠ[𝓝 r] fun r => 1 - r := by
    filter_upwards [Iio_mem_nhds h] with x hx using hooke_of_lt hx
  rw [this.deriv_eq]
  simp

theorem deriv_hooke_of_gt {r : ℝ} (h : 1 < r) : deriv hooke r = 0 := by
  have : hooke =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds h] with x hx using hooke_of_ge hx.le
  rw [this.deriv_eq]
  simp

theorem diffusion_hooke {ρ : ℝ} (h : 1 < ρ) : diffusion 1 hooke ρ = 1 / ρ ^ 2 := by
  have h0 : 0 < ρ := by linarith
  have h1 : 1 / ρ < 1 := by rw [div_lt_one h0]; exact h
  unfold diffusion
  rw [deriv_hooke_of_lt h1]
  field_simp

theorem diffusion_hooke_of_lt {ρ : ℝ} (h0 : 0 < ρ) (h : ρ < 1) : diffusion 1 hooke ρ = 0 := by
  have h1 : 1 < 1 / ρ := by rw [lt_div_iff₀ h0]; linarith
  unfold diffusion
  rw [deriv_hooke_of_gt h1]
  simp

theorem hooke_continuous : Continuous hooke := by
  unfold hooke
  fun_prop

theorem hooke_memLp : MemLp hooke 2 (volume.restrict (Ioi (0 : ℝ))) := by
  rw [memLp_two_iff_integrable_sq (hooke_continuous.aestronglyMeasurable)]
  refine Integrable.mono' (g := (Ioc (0 : ℝ) 1).indicator fun _ => (1 : ℝ))
    ((integrable_indicator_iff measurableSet_Ioc).2
      ((integrableOn_const (by simp)).mono_set (subset_refl _))) 
    (hooke_continuous.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases h : r ≤ 1
  · have h1 : hooke r ≤ 1 := by unfold hooke; exact max_le (by linarith [mem_Ioi.1 hr]) zero_le_one
    have h2 : 0 ≤ hooke r := le_max_right _ _
    rw [indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr, h⟩)]
    exact pow_le_one₀ h2 h1
  · rw [hooke_of_ge (by linarith [not_le.1 h])]
    simpa using indicator_nonneg (fun _ _ => zero_le_one) r

/-- The weak derivative `-1_{r < 1}` of Hooke's force. -/
noncomputable def hookeDeriv (r : ℝ) : ℝ := if r < 1 then -1 else 0

theorem hooke_of_le {x : ℝ} (h : x ≤ 1) : hooke x = 1 - x := by
  unfold hooke
  exact max_eq_left (by linarith)

theorem hookeDeriv_memLp : MemLp hookeDeriv 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : Measurable hookeDeriv := by
    unfold hookeDeriv
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine Integrable.mono' (g := (Ioc (0 : ℝ) 1).indicator fun _ => (1 : ℝ))
    ((integrable_indicator_iff measurableSet_Ioc).2
      ((integrableOn_const (by simp)).mono_set (subset_refl _)))
    (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases h : r ≤ 1
  · rw [indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr, h⟩)]
    unfold hookeDeriv
    split_ifs <;> norm_num
  · have : hookeDeriv r = 0 := by
      simp [hookeDeriv, not_lt.2 (not_le.1 h).le]
    rw [this]
    simpa using indicator_nonneg (fun _ _ => zero_le_one) r

/-- Hooke's force has the weak derivative `-1_{r < 1}` on `(0, ∞)`. -/
theorem hooke_weakDeriv (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioi 0) :
    ∫ x in Ioi (0 : ℝ), hooke x * deriv φ x = -∫ x in Ioi (0 : ℝ), hookeDeriv x * φ x := by
  have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h))
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun x hx => by
        have : 1 < x := by
          by_contra hle
          exact hx.2 ⟨hx.1, not_lt.1 hle⟩
        simp [hooke_of_ge this.le]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun x hx => by
        have : 1 < x := by
          by_contra hle
          exact hx.2 ⟨hx.1, not_lt.1 hle⟩
        simp [hookeDeriv, not_lt.2 this.le]),
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : ∫ x in (0 : ℝ)..1, hooke x * deriv φ x = ∫ x in (0 : ℝ)..1, (1 - x) * deriv φ x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      simp [hooke_of_le hx.2]
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
    rw [ae_iff]
    simp
  have h2 : ∫ x in (0 : ℝ)..1, hookeDeriv x * φ x = ∫ x in (0 : ℝ)..1, (-1) * φ x :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [hne] with x hx hx1
      have : x < 1 := lt_of_le_of_ne (by simpa using hx1.2) hx
      simp [hookeDeriv, this])
  have h3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun x : ℝ => 1 - x) (u' := fun _ => -1) (v := φ) (v' := deriv φ)
    (fun x _ => by simpa using (hasDerivAt_id x).const_sub 1)
    (fun x _ => (hd x).hasDerivAt)
    (by simp) (hdc.intervalIntegrable 0 1)
  rw [h1, h2, h3]
  simp [hφ0]

/-- Hooke's force satisfies the assumptions on the forces for `η = 1` and `ρeq = 1`. -/
theorem hooke_assumptions : ForceAssumptions 1 hooke 1 where
  h1 := ⟨hooke_memLp, hookeDeriv, hookeDeriv_memLp,
    fun φ hφ _ hs => hooke_weakDeriv φ hφ hs⟩
  smooth := by
    have h : ContDiffOn ℝ 3 (fun ρ : ℝ => 1 - 1 / ρ) (Ioi 1) :=
      (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun x hx =>
        (lt_trans zero_lt_one hx).ne'))
    refine h.congr fun ρ hρ => ?_
    have h0 : 0 < ρ := lt_trans zero_lt_one hρ
    exact hooke_of_lt (by rw [div_lt_one h0]; exact hρ)
  force_zero ρ h0 hρ := hooke_of_ge (by rw [le_div_iff₀ h0]; linarith)
  deriv_zero ρ h0 hρ := deriv_hooke_of_gt (by rw [lt_div_iff₀ h0]; linarith)
  pos ρ hρ := by
    have h0 : 0 < ρ := lt_trans zero_lt_one hρ
    have h1 : 1 / ρ < 1 := by rw [div_lt_one h0]; exact hρ
    refine ⟨?_, ?_⟩
    · rw [hooke_of_lt h1]
      linarith
    · rw [deriv_hooke_of_lt h1]
      norm_num
  diffusion_smooth := by
    have h : ContDiffOn ℝ 2 (fun ρ : ℝ => 1 / ρ ^ 2) (Ioi 1) :=
      contDiffOn_const.div (contDiffOn_id.pow 2) fun x hx =>
        pow_ne_zero 2 (lt_trans zero_lt_one hx).ne'
    exact h.congr fun ρ hρ => diffusion_hooke hρ
  diffusion_bdd R := by
    refine ⟨max 1 |diffusion 1 hooke 1|, fun ρ hρ => ?_⟩
    rcases lt_trichotomy ρ 1 with h | h | h
    · rw [diffusion_hooke_of_lt hρ.1 h]
      simp
    · rw [h]
      exact le_max_right _ _
    · rw [diffusion_hooke h]
      refine le_trans ?_ (le_max_left _ _)
      rw [abs_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      nlinarith
  diffusion_pos R := by
    refine ⟨1 / (max R 1) ^ 2, by positivity, fun ρ hρ hρR => ?_⟩
    rw [diffusion_hooke hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : ρ ≤ max R 1 := le_trans hρR.le (le_max_left _ _)
    nlinarith

theorem growth_smooth : ContDiff ℝ 3 growth := by
  have h : ContDiff ℝ 3 fun ρ : ℝ => expNegInvGlue (2 - ρ) :=
    (expNegInvGlue.contDiff (n := 3)).comp (contDiff_const.sub contDiff_id)
  exact h

theorem deriv_growth_neg {ρ : ℝ} (h : ρ < 2) : deriv growth ρ < 0 := by
  have hx : 0 < 2 - ρ := by linarith
  have hf : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹))
      (Real.exp (-(2 - ρ)⁻¹) * ((2 - ρ) ^ 2)⁻¹) (2 - ρ) := by
    simpa using (hasDerivAt_inv hx.ne').neg.exp
  have hev : expNegInvGlue =ᶠ[𝓝 (2 - ρ)] fun x => Real.exp (-x⁻¹) := by
    filter_upwards [Ioi_mem_nhds hx] with x hx'
    simp [expNegInvGlue, not_le.2 hx']
  have h2 : HasDerivAt (fun ρ : ℝ => 2 - ρ) (-1) ρ := by
    simpa using (hasDerivAt_id ρ).const_sub 2
  have h3 : HasDerivAt (fun x : ℝ => expNegInvGlue (2 - x))
      (Real.exp (-(2 - ρ)⁻¹) * ((2 - ρ) ^ 2)⁻¹ * -1) ρ :=
    (hf.congr_of_eventuallyEq hev).comp ρ h2
  have hg : deriv growth ρ = Real.exp (-(2 - ρ)⁻¹) * ((2 - ρ) ^ 2)⁻¹ * -1 := h3.deriv
  rw [hg]
  have : 0 < Real.exp (-(2 - ρ)⁻¹) * ((2 - ρ) ^ 2)⁻¹ := by positivity
  linarith

/-- The parameters of the test: `s₀ = 0`, `η_A = η_B = 1`, `ρ_A^eq = ρ_B^eq = 1`, `ρ^M = 2`,
Hooke's forces and the growth rate `growth`. -/
noncomputable def params : Params where
  s0 := 0
  ηA := 1
  ηB := 1
  ρeqA := 1
  ρeqB := 1
  ρM := 2
  FA := hooke
  FB := hooke
  G := growth
  ηA_pos := one_pos
  ηB_pos := one_pos
  ρeqA_pos := one_pos
  ρeqB_pos := one_pos
  ρeqA_lt_ρM := by norm_num

/-- The assumptions of the existence and travelling-wave theorems hold for the parameters
`params`. -/
example : Assumptions params where
  forceA := hooke_assumptions
  forceB := hooke_assumptions
  G_smooth := growth_smooth
  G_pos ρ hρ := by
    have h2 : ρ < 2 := hρ.2
    exact expNegInvGlue.pos_of_pos (by linarith)
  G_zero ρ hρ := by
    have h2 : (2 : ℝ) ≤ ρ := hρ
    exact expNegInvGlue.zero_of_nonpos (by linarith)
  G_deriv_neg ρ hρ := by
    have h2 : ρ < 2 := hρ.2
    exact deriv_growth_neg h2

/-- The initial data `ρ_A⁰ = ρ_B⁰ = 1` (the equilibrium densities) on `[0, 1]` and `[1, 2]` are
admissible for the parameters `params`. -/
example : InitialData params 1 2 (fun _ => 1) (fun _ => 1) where
  order := by norm_num [params]
  smoothA := contDiffOn_const
  smoothB := contDiffOn_const
  geA _ _ := le_refl _
  geB _ _ := le_refl _
  bc0 := by simp [params]
  balance := by simp [params]
  velocity := by simp [params]
  bc2 := by simp [params, hooke_of_ge]

end DomainsTest.Biology.CancerGenomics.TwoPopulationFreeBoundary
