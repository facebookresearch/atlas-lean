/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.InformationVaccinationFinalSize
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper


/-!
# Final-size relations under information-driven vaccination

This module defines `finalSizeFunction x = Real.log x / (x - 1)` and
`finalSizeLevel β ρ₀ S₀ k = β * (1 - ρ₀) * S₀ / k`. It proves
`final_size_information_driven_vaccination`: the vaccination formula and its exponential
bound, the cumulative-incidence and logarithmic identities, and the strict decrease of
`finalSizeFunction` on `(0, 1)`, its right-hand limit `+∞` at zero and left-hand limit `1`
at one. For every positive `k` with `finalSizeLevel β ρ₀ S₀ k` greater than one, it gives a
unique root in `(0, 1)` of `finalSizeFunction x = finalSizeLevel β ρ₀ S₀ k`.

Sources: S. Ghosh, M. Banerjee and V. Volpert, "An Age-Distributed Immuno-Epidemiological Model
with Information-Based Vaccination Decision", Mathematics 14 (2025), 162, Section 2.2,
condition (10), Section 3, equations (11)–(15) with `ε = 1`, and Section 3.2, equations (20)–(23),
https://doi.org/10.3390/math14010162. The same authors, "An age-distributed immuno-epidemiological
model with information-based vaccination decision", arXiv:2404.00365v1 (2024), Section 2,
condition (2.10), and Section 4, equations (4.1)–(4.5) and estimates (4.6)–(4.13),
https://doi.org/10.48550/arXiv.2404.00365.
-/

@[expose] public section

namespace WantedExt.Biology.InformationDrivenVaccinationFinalSizeWanted

open Domains.Biology.Epidemiology.InformationVaccinationFinalSize
open Filter MeasureTheory
open scoped Topology

/-- The function $\mathcal G(x)=\ln x/(x-1)$, the auxiliary final-size function on $(0,1)$. -/
noncomputable def finalSizeFunction (x : ℝ) : ℝ :=
  Real.log x / (x - 1)

/-- The level $\Lambda=\beta(1-\rho_0)S_0/k$ determined by transmission, initial susceptibility and
the minimal vaccination propensity $k$. -/
noncomputable def finalSizeLevel (β ρ₀ S₀ k : ℝ) : ℝ :=
  β * (1 - ρ₀) * S₀ / k

private theorem finalSizeFunction_strictAnti :
    StrictAntiOn finalSizeFunction (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have h := strictConcaveOn_log_Ioi.slope_anti_adjacent hx.1
    (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hxy hy.2
  simp only [Real.log_one, zero_sub] at h
  have hdenxy : 0 < y - x := sub_pos.mpr hxy
  have hdeny : 0 < 1 - y := sub_pos.mpr hy.2
  have hdenx : 0 < 1 - x := sub_pos.mpr hx.2
  have h' : -Real.log y * (y - x) < (Real.log y - Real.log x) * (1 - y) :=
    (div_lt_div_iff₀ hdeny hdenxy).mp h
  change Real.log y / (y - 1) < Real.log x / (x - 1)
  rw [← neg_sub (1 : ℝ) y, ← neg_sub (1 : ℝ) x, div_neg, div_neg,
    ← neg_div, ← neg_div, div_lt_div_iff₀ hdeny hdenx]
  nlinarith

private theorem finalSizeFunction_tendsto_zero :
    Tendsto finalSizeFunction (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with x hx hx1
  change -Real.log x ≤ Real.log x / (x - 1)
  rw [le_div_iff_of_neg (sub_neg.mpr hx1)]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le (Real.log_neg hx hx1).le]

private theorem finalSizeFunction_tendsto_one :
    Tendsto finalSizeFunction (𝓝[<] 1) (𝓝 1) := by
  have h := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto_slope
  simpa only [inv_one] using (h.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))).congr
    (fun x => by simp [slope_def_field, finalSizeFunction])

private theorem finalSizeFunction_continuous :
    ContinuousOn finalSizeFunction (Set.Ioo 0 1) := by
  refine (Real.continuousOn_log.mono (fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) => hx.1.ne')).div
    (continuousOn_id.sub continuousOn_const) ?_
  intro x hx
  exact sub_ne_zero.mpr hx.2.ne

private theorem finalSizeFunction_root (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ finalSizeFunction x = Λ := by
  have hleft : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 1 ∧ Λ ≤ finalSizeFunction x := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
      finalSizeFunction_tendsto_zero.eventually (eventually_ge_atTop Λ)] with x hx hx1 hΛx
    exact ⟨⟨hx, hx1⟩, hΛx⟩
  have hright : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo 0 1 ∧ finalSizeFunction x ≤ Λ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
      finalSizeFunction_tendsto_one.eventually (eventually_lt_nhds hΛ)] with x hx hx0 hxΛ
    exact ⟨⟨hx0, hx⟩, hxΛ.le⟩
  obtain ⟨a, ha, hΛa⟩ := hleft.exists
  obtain ⟨b, hb, hbΛ⟩ := hright.exists
  obtain ⟨x, hx, hxΛ⟩ := finalSizeFunction_continuous.surjOn_Icc hb ha ⟨hbΛ, hΛa⟩
  refine ⟨x, ⟨hx, hxΛ⟩, fun y hy => ?_⟩
  exact finalSizeFunction_strictAnti.injOn hy.1 hx (hy.2.trans hxΛ.symm)

private theorem linear_decay_formula (q a : ℝ → ℝ)
    (hq0 : 0 ≤ q 0) (ha : ∀ t : ℝ, 0 ≤ t → 0 ≤ a t)
    (ha_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable a volume 0 T)
    (hq : ∀ t : ℝ, 0 ≤ t → HasDerivAt q (-(a t * q t)) t)
    (T : ℝ) (hT : 0 ≤ T) :
    q T = q 0 * Real.exp (-(∫ t in 0..T, a t)) := by
  have hc : ContinuousOn q (Set.Ici 0) :=
    fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have hsquare : AntitoneOn (fun t => q t * q t) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => -(a t * q t) * q t + q t * -(a t * q t))
      (convex_Ici 0) (hc.mul hc) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht ⊢
      exact ((hq t ht.le).mul (hq t ht.le)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      nlinarith [ha t ht.le, sq_nonneg (q t)]
  by_cases hz : q 0 = 0
  · have h := hsquare (by simp) hT hT
    dsimp only at h
    rw [hz] at h ⊢
    nlinarith [sq_nonneg (q T)]
  have hq0_pos : 0 < q 0 := lt_of_le_of_ne hq0 (Ne.symm hz)
  have hnz : ∀ t : ℝ, 0 ≤ t → q t ≠ 0 := by
    intro t ht hzero
    let K : ℝ := ∫ u in 0..t, a u
    let ε : ℝ := q 0 * q 0 * Real.exp (-(2 * K)) / 2
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hden : ∀ u : ℝ, 0 < q u * q u + ε :=
      fun u => add_pos_of_nonneg_of_pos (mul_self_nonneg _) hε
    have hf : ContinuousOn (fun u => 2 * (q u * q u) / (q u * q u + ε))
        (Set.uIcc 0 t) := by
      refine (continuousOn_const.mul (hc.mul hc)).div
        ((hc.mul hc).add continuousOn_const) (fun u _ => (hden u).ne') |>.mono ?_
      rw [Set.uIcc_of_le ht]
      exact Set.Icc_subset_Ici_self
    have hi := (ha_int t ht).mul_continuousOn hf
    have hder : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun v => Real.log (q v * q v + ε))
          (-(a u * (2 * (q u * q u) / (q u * q u + ε)))) u := by
      intro u hu
      rw [Set.uIcc_of_le ht] at hu
      convert (((hq u hu.1).mul (hq u hu.1)).add_const ε).log (hden u).ne' using 1
      simp only [Pi.mul_apply]
      field_simp [(hden u).ne']
      ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi.neg
    rw [intervalIntegral.integral_neg, hzero, zero_mul, zero_add] at heq
    have hbound : (∫ u in 0..t, a u * (2 * (q u * q u) / (q u * q u + ε))) ≤ 2 * K := by
      have h := intervalIntegral.integral_mono_on ht hi ((ha_int t ht).const_mul 2)
        (fun u hu => by
          have hf_le : 2 * (q u * q u) / (q u * q u + ε) ≤ 2 := by
            rw [div_le_iff₀ (hden u)]
            linarith
          nlinarith [ha u hu.1])
      simpa [intervalIntegral.integral_const_mul, K] using h
    have hlog : Real.log (q 0 * q 0) - 2 * K ≤ Real.log ε := by
      have h := Real.log_le_log (mul_pos hq0_pos hq0_pos)
        (le_add_of_nonneg_right hε.le)
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (mul_pos hq0_pos hq0_pos),
      Real.exp_log hε] at hexp
    dsimp [ε] at hexp
    nlinarith [mul_pos (mul_pos hq0_pos hq0_pos) (Real.exp_pos (-(2 * K)))]
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < q t := by
    intro t ht
    by_contra! hnonpos
    obtain ⟨u, hu, hzero⟩ := intermediate_value_Icc' ht (hc.mono Set.Icc_subset_Ici_self)
      ⟨hnonpos, hq0_pos.le⟩
    exact hnz u hu.1 hzero
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u => Real.log (q u)) (-a t) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    convert (hq t ht.1).log (hnz t ht.1) using 1
    field_simp [hnz t ht.1]
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (ha_int T hT).neg
  rw [intervalIntegral.integral_neg] at heq
  calc
    q T = Real.exp (Real.log (q T)) := (Real.exp_log (hpos T hT)).symm
    _ = Real.exp (Real.log (q 0) + -(∫ t in 0..T, a t)) := by congr 1; linarith
    _ = q 0 * Real.exp (-(∫ t in 0..T, a t)) := by
      rw [Real.exp_add, Real.exp_log hq0_pos]

/-- Final-size relations for the age-independent model with fully effective vaccination,
where `β` denotes the scaled transmission coefficient `β̂ / N` and the information index is
`m (I t)`. The recovery and death kernels are nonnegative, locally interval integrable on
nonnegative times, and have combined cohort mass at most one. Kernel integrability is an
explicit regularity condition ensuring that the cohort and finite-time convolution integrals
are genuine integrals rather than the default value of a nonintegrable Bochner integral.

The susceptible trajectory and its assumed final limit are positive; the initial vaccinated
proportion lies in `[0, 1]`. The propensity is nonnegative and locally interval integrable along
the trajectory. Incidence and residual infectious exposure are integrable on `(0, ∞)`.
These finiteness and positivity hypotheses make both final-size identities meaningful;
existence of the final limit is a hypothesis. The differential equations supply trajectory
continuity for finite-time convolutions.

The conclusions give the vaccination formula, cumulative-incidence and logarithmic identities,
the exponential bound under a positive lower bound on propensity, and the monotonicity,
endpoint limits and unique level-set root of the auxiliary function. The root is not asserted
to equal the final susceptible fraction.

Sources: S. Ghosh, M. Banerjee and V. Volpert, "An Age-Distributed Immuno-Epidemiological Model
with Information-Based Vaccination Decision", Mathematics 14 (2025), 162, Section 2.2,
condition (10), Section 3, equations (11)–(15) with `ε = 1`, and Section 3.2, equations (20)–(23),
https://doi.org/10.3390/math14010162. The same authors, "An age-distributed immuno-epidemiological
model with information-based vaccination decision", arXiv:2404.00365v1 (2024), Section 2,
condition (2.10), and Section 4, equations (4.1)–(4.5) and estimates (4.6)–(4.13),
https://doi.org/10.48550/arXiv.2404.00365. -/
public theorem final_size_information_driven_vaccination
    (β S₀ ρ₀ Sf : ℝ) (S I R D ρ r d m P : ℝ → ℝ)
    (hβ : 0 ≤ β)
    (hS₀ : S 0 = S₀) (hρ₀ : ρ 0 = ρ₀)
    (hS_pos : ∀ t : ℝ, 0 ≤ t → 0 < S t)
    (hI_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ I t)
    (hρ₀_nonneg : 0 ≤ ρ₀) (hρ₀_le_one : ρ₀ ≤ 1)
    (hSf_pos : 0 < Sf) (hSf : Tendsto S atTop (𝓝 Sf))
    (hr_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t)
    (hd_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ d t)
    (hr_integrable : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hd_integrable : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable d volume 0 T)
    (hcohort : ∀ ζ t₀ : ℝ, 0 ≤ ζ → ζ < t₀ →
      (∫ ξ in ζ..t₀, (r (ξ - ζ) + d (ξ - ζ))) ≤ 1)
    (hP_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ P (m (I t)))
    (hP_integrable : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t => P (m (I t))) volume 0 T)
    (hJ_integrable : IntegrableOn (incidence β S ρ I) (Set.Ioi 0) volume)
    (hexposure_integrable : IntegrableOn (fun t => (1 - ρ t) * I t) (Set.Ioi 0) volume)
    (hS : ∀ t : ℝ, 0 ≤ t → HasDerivAt S (-incidence β S ρ I t) t)
    (hI : ∀ t : ℝ, 0 ≤ t → HasDerivAt I
      (incidence β S ρ I t - (∫ ζ in 0..t, r (t - ζ) * incidence β S ρ I ζ) -
        (∫ ζ in 0..t, d (t - ζ) * incidence β S ρ I ζ)) t)
    (hR : ∀ t : ℝ, 0 ≤ t → HasDerivAt R
      (∫ ζ in 0..t, r (t - ζ) * incidence β S ρ I ζ) t)
    (hD : ∀ t : ℝ, 0 ≤ t → HasDerivAt D
      (∫ ζ in 0..t, d (t - ζ) * incidence β S ρ I ζ) t)
    (hρ : ∀ t : ℝ, 0 ≤ t → HasDerivAt ρ (P (m (I t)) * (1 - ρ t)) t) :
    (∀ t : ℝ, 0 ≤ t →
      1 - ρ t = (1 - ρ₀) * Real.exp (-(∫ ζ in 0..t, P (m (I ζ))))) ∧
    (S₀ - Sf = ∫ t in Set.Ioi 0, incidence β S ρ I t) ∧
    (Real.log (S₀ / Sf) = β * ∫ t in Set.Ioi 0, (1 - ρ t) * I t) ∧
    (∀ k : ℝ, 0 < k → (∀ t : ℝ, 0 ≤ t → k ≤ P (m (I t))) →
      ∀ t : ℝ, 0 ≤ t → 1 - ρ t ≤ (1 - ρ₀) * Real.exp (-k * t)) ∧
    StrictAntiOn finalSizeFunction (Set.Ioo 0 1) ∧
    Tendsto finalSizeFunction (𝓝[>] 0) atTop ∧
    Tendsto finalSizeFunction (𝓝[<] 1) (𝓝 1) ∧
    (∀ k : ℝ, 0 < k → 1 < finalSizeLevel β ρ₀ S₀ k →
      ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ finalSizeFunction x = finalSizeLevel β ρ₀ S₀ k)
    := by
  have _ := hβ
  have _ := hI_nonneg
  have _ := hρ₀_nonneg
  have _ := hr_nonneg
  have _ := hd_nonneg
  have _ := hr_integrable
  have _ := hd_integrable
  have _ := hcohort
  have _ := hI
  have _ := hR
  have _ := hD
  have hvacc : ∀ t : ℝ, 0 ≤ t →
      1 - ρ t = (1 - ρ₀) * Real.exp (-(∫ ζ in 0..t, P (m (I ζ)))) := by
    intro t ht
    have h := linear_decay_formula (fun u => 1 - ρ u) (fun u => P (m (I u)))
      (by rw [hρ₀]; exact sub_nonneg.mpr hρ₀_le_one) hP_nonneg hP_integrable
      (fun u hu => (hρ u hu).const_sub 1) t ht
    simpa only [hρ₀] using h
  have hinc : S₀ - Sf = ∫ t in Set.Ioi 0, incidence β S ρ I t := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (hS 0 le_rfl).continuousAt.continuousWithinAt
      (fun t ht => hS t ht.le) hJ_integrable.neg hSf
    rw [integral_neg, hS₀] at h
    linarith
  have hlog_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun u => Real.log (S u)) (-(β * ((1 - ρ t) * I t))) t := by
    intro t ht
    convert (hS t ht).log (hS_pos t ht).ne' using 1
    unfold incidence
    field_simp [(hS_pos t ht).ne']
  have hlog : Real.log (S₀ / Sf) = β * ∫ t in Set.Ioi 0, (1 - ρ t) * I t := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (hlog_deriv 0 le_rfl).continuousAt.continuousWithinAt
      (fun t ht => hlog_deriv t ht.le) (hexposure_integrable.const_mul β).neg
      ((Real.continuousAt_log hSf_pos.ne').tendsto.comp hSf)
    rw [integral_neg, integral_const_mul, hS₀] at h
    rw [Real.log_div (by rw [← hS₀]; exact (hS_pos 0 le_rfl).ne') hSf_pos.ne']
    linarith
  refine ⟨hvacc, hinc, hlog, ?_, finalSizeFunction_strictAnti,
    finalSizeFunction_tendsto_zero, finalSizeFunction_tendsto_one, ?_⟩
  · intro k hk hkP t ht
    rw [hvacc t ht]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hρ₀_le_one)
    apply Real.exp_le_exp.mpr
    have h := intervalIntegral.integral_mono_on ht (intervalIntegrable_const)
      (hP_integrable t ht) (fun u hu => hkP u hu.1)
    convert neg_le_neg h using 1
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  · intro k hk hlevel
    exact finalSizeFunction_root (finalSizeLevel β ρ₀ S₀ k) hlevel

end WantedExt.Biology.InformationDrivenVaccinationFinalSizeWanted
