/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Double-exponential sigmoid spike-to-fluorescence model

This module defines the single-spike kernel, rectified calcium, sigmoid and Hill fluorescence
responses, peak time, and Laplace response of the double-exponential sigmoid
spike-to-fluorescence forward model, and proves `doubleExponentialSigmoid_model`: given a
probability measure, Gaussian marginal laws for the internal and external noise, summability
of the spike sums at every time, and rise and decay times `τr > 0` and `τd > 0`, the calcium,
fluorescence, and Hill equations hold by unfolding; the kernel attains its maximum over
`s ≥ 0` at `peakTime τr τd`; for `ζ.re > -1 / τd`, the integrand
`exp (-ζ s) * spikeKernel τr τd s` is integrable on `[0, ∞)` and its integral is
`1 / (ζ + 1 / τd) - 1 / (ζ + 1 / τd + 1 / τr)`; the magnitude of the transform at `ω * I`
is nonincreasing for `ω ≥ 0` and tends to zero as `ω → ∞`. The proof uses only the
positivity of the time constants; the measure, noise-law, and summability hypotheses are
interface assumptions the proof does not need.

Source: Z. Wei, B. J. Lin, T. W. Chen, K. Daie, K. Svoboda, and S. Druckmann,
"A comparison of neuronal population dynamics measured with calcium imaging and
electrophysiology", PLoS Computational Biology 16:e1008198 (2020), Methods, spike-to-fluorescence
model, equations (1) and (2), https://doi.org/10.1371/journal.pcbi.1008198.
-/

@[expose] public section

namespace WantedExt.Biology.DoubleExponentialSigmoidWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- The single-spike response $h(s) = e^{-s/\tau_d}\,(1 - e^{-s/\tau_r})$ for rise and decay times
$\tau_r$ and $\tau_d$, evaluated at elapsed times $s \ge 0$. -/
noncomputable def spikeKernel (τr τd s : ℝ) : ℝ :=
  Real.exp (-s / τd) * (1 - Real.exp (-s / τr))

/-- The rectified calcium $c(t) = \max\bigl(0, \sum_{t_j < t} h(t - t_j) + n_i(t)\bigr)$, where
$h$ is `spikeKernel τr τd`, the $t_j$ are the spike times and $n_i$ is the internal noise. Indexed
spikes retain multiplicity; internal noise is added before rectification. -/
noncomputable def calcium {ι Ω : Type*} (spikeTime : ι → ℝ) (τr τd : ℝ)
    (internalNoise : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  max 0 ((∑' j : {j : ι // spikeTime j < t},
    spikeKernel τr τd (t - spikeTime j)) + internalNoise t ω)

/-- The fluorescence $F_m\,\sigma\bigl(k\,(c(t) - c_{1/2})\bigr) + n_e(t)$, where
$\sigma(x) = 1/(1 + e^{-x})$ is the logistic function, $c$ is the rectified calcium (`calcium`),
$F_m$ (`Fm`) is the amplitude, $k$ the steepness, $c_{1/2}$ (`cHalf`) the calcium level at which
the sigmoid term is $F_m/2$, and $n_e$ the external noise, added after the calcium
transformation. -/
noncomputable def fluorescence {ι Ω : Type*} (spikeTime : ι → ℝ)
    (τr τd Fm k cHalf : ℝ) (internalNoise externalNoise : ℝ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  Fm * Real.sigmoid (k * (calcium spikeTime τr τd internalNoise t ω - cHalf)) +
    externalNoise t ω

/-- The elapsed time $\tau_r \log(1 + \tau_d/\tau_r)$. For $\tau_r, \tau_d > 0$ this is where the
single-spike response peaks, as `doubleExponentialSigmoid_model` states. -/
noncomputable def peakTime (τr τd : ℝ) : ℝ :=
  τr * Real.log (1 + τd / τr)

/-- Unilateral Laplace transform of the single-spike response. -/
noncomputable def laplaceResponse (τr τd : ℝ) (ζ : ℂ) : ℂ :=
  ∫ s : ℝ in Set.Ici 0,
    Complex.exp (-ζ * (s : ℂ)) * (spikeKernel τr τd s : ℂ)

/-- The Hill fluorescence response $F_{\max}\,c^n/(c^n + K_d)$ at calcium level $c$; `n` is a real
Hill exponent. -/
noncomputable def hillResponse (Fmax n Kd c : ℝ) : ℝ :=
  Fmax * c ^ n / (c ^ n + Kd)

/-- The Hill fluorescence $F_{\max}\,c(t)^n/(c(t)^n + K_d) + n_e(t)$, with $c$ the rectified calcium
(`calcium`) and $n_e$ the external noise, as in the sigmoid model. -/
noncomputable def hillFluorescence {ι Ω : Type*} (spikeTime : ι → ℝ)
    (τr τd Fmax n Kd : ℝ) (internalNoise externalNoise : ℝ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  hillResponse Fmax n Kd (calcium spikeTime τr τd internalNoise t ω) + externalNoise t ω

private theorem spikeKernel_hasDerivAt (τr τd s : ℝ) :
    HasDerivAt (spikeKernel τr τd)
      (Real.exp (-s / τd) * ((1 / τr + 1 / τd) * Real.exp (-s / τr) - 1 / τd)) s := by
  have hu : HasDerivAt (fun s : ℝ => -s / τd) (-1 / τd) s := by
    have h2 : (fun s : ℝ => -s / τd) = fun s => (-1 / τd) * s := by ext s; ring
    rw [h2]
    simpa using (hasDerivAt_id s).const_mul (-1 / τd)
  have hv : HasDerivAt (fun s : ℝ => -s / τr) (-1 / τr) s := by
    have h2 : (fun s : ℝ => -s / τr) = fun s => (-1 / τr) * s := by ext s; ring
    rw [h2]
    simpa using (hasDerivAt_id s).const_mul (-1 / τr)
  have he1 := hu.exp
  have he2 := hv.exp
  have hmul := he1.mul (he2.const_sub 1)
  unfold spikeKernel
  convert hmul using 2
  ring

private theorem peakTime_nonneg (τr τd : ℝ) (hτr : 0 < τr) (hτd : 0 < τd) :
    0 ≤ peakTime τr τd := by
  unfold peakTime
  apply mul_nonneg hτr.le
  apply Real.log_nonneg
  have h : (0 : ℝ) < τd / τr := div_pos hτd hτr
  linarith

private theorem spikeKernel_le_peak (τr τd : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (s : ℝ) (hs : 0 ≤ s) :
    spikeKernel τr τd s ≤ spikeKernel τr τd (peakTime τr τd) := by
  have hτrne : τr ≠ 0 := ne_of_gt hτr
  have hτdne : τd ≠ 0 := ne_of_gt hτd
  have hC : (0 : ℝ) < 1 / τr + 1 / τd :=
    add_pos (one_div_pos.mpr hτr) (one_div_pos.mpr hτd)
  have g_anti : Antitone (fun s : ℝ => (1 / τr + 1 / τd) * Real.exp (-s / τr) - 1 / τd) := by
    intro a b hab
    simp only [sub_le_sub_iff_right]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hτr.le
    exact neg_le_neg hab
  have hX : (0 : ℝ) < 1 + τd / τr := by
    have h : (0 : ℝ) < τd / τr := div_pos hτd hτr
    linarith
  have hexp : Real.exp (-(peakTime τr τd) / τr) = (1 + τd / τr)⁻¹ := by
    have harg : -(peakTime τr τd) / τr = -Real.log (1 + τd / τr) := by
      unfold peakTime
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log hX]
  have hCval : (1 / τr + 1 / τd) * (1 + τd / τr)⁻¹ = 1 / τd := by
    have hXne : (1 : ℝ) + τd / τr ≠ 0 := ne_of_gt hX
    field_simp
    ring
  have g_peak : (1 / τr + 1 / τd) * Real.exp (-(peakTime τr τd) / τr) - 1 / τd = 0 := by
    rw [hexp, hCval, sub_self]
  have hderiv : ∀ s : ℝ, deriv (spikeKernel τr τd) s =
      Real.exp (-s / τd) * ((1 / τr + 1 / τd) * Real.exp (-s / τr) - 1 / τd) :=
    fun s => (spikeKernel_hasDerivAt τr τd s).deriv
  have hsign_le : ∀ s : ℝ, s ≤ peakTime τr τd → 0 ≤ deriv (spikeKernel τr τd) s := by
    intro s hs
    rw [hderiv s]
    apply mul_nonneg (Real.exp_pos _).le
    have hle : (1 / τr + 1 / τd) * Real.exp (-(peakTime τr τd) / τr) - 1 / τd ≤
        (1 / τr + 1 / τd) * Real.exp (-s / τr) - 1 / τd := g_anti hs
    rw [g_peak] at hle
    exact hle
  have hsign_ge : ∀ s : ℝ, peakTime τr τd ≤ s → deriv (spikeKernel τr τd) s ≤ 0 := by
    intro s hs
    rw [hderiv s]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have hle : (1 / τr + 1 / τd) * Real.exp (-s / τr) - 1 / τd ≤
        (1 / τr + 1 / τd) * Real.exp (-(peakTime τr τd) / τr) - 1 / τd := g_anti hs
    rw [g_peak] at hle
    exact hle
  have hcont : Continuous (spikeKernel τr τd) :=
    continuous_iff_continuousAt.mpr (fun s => (spikeKernel_hasDerivAt τr τd s).continuousAt)
  have hmono : MonotoneOn (spikeKernel τr τd) (Set.Icc 0 (peakTime τr τd)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 _) hcont.continuousOn _ _
    · intro s _
      exact (spikeKernel_hasDerivAt τr τd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact hsign_le s hs.2.le
  have hanti : AntitoneOn (spikeKernel τr τd) (Set.Ici (peakTime τr τd)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hcont.continuousOn _ _
    · intro s _
      exact (spikeKernel_hasDerivAt τr τd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact hsign_ge s hs.le
  rcases le_total s (peakTime τr τd) with hle | hle
  · exact hmono (Set.mem_Icc.mpr ⟨hs, hle⟩)
      (Set.mem_Icc.mpr ⟨peakTime_nonneg τr τd hτr hτd, le_rfl⟩) hle
  · exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hle) hle

private theorem laplace_part (τr τd : ℝ) (hτr : 0 < τr) (hτd : 0 < τd) (ζ : ℂ)
    (hζ : -1 / τd < ζ.re) :
    IntegrableOn (fun s : ℝ => Complex.exp (-ζ * (s : ℂ)) * (spikeKernel τr τd s : ℂ))
      (Set.Ici 0) ∧
    laplaceResponse τr τd ζ =
      1 / (ζ + 1 / (τd : ℂ)) - 1 / (ζ + 1 / (τd : ℂ) + 1 / (τr : ℂ)) := by
  have h1τd : (0 : ℝ) < 1 / τd := one_div_pos.mpr hτd
  have h1τr : (0 : ℝ) < 1 / τr := one_div_pos.mpr hτr
  rw [neg_div] at hζ
  have hcastτd : (1 : ℂ) / (τd : ℂ) = ((1 / τd : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
  have hcastτr : (1 : ℂ) / (τr : ℂ) = ((1 / τr : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
  have hreA : (-(ζ + 1 / (τd : ℂ))).re < 0 := by
    rw [hcastτd]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith [hζ]
  have hreB : (-(ζ + 1 / (τd : ℂ) + 1 / (τr : ℂ))).re < 0 := by
    rw [hcastτd, hcastτr]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith [hζ, h1τr]
  have eA : IntegrableOn (fun s : ℝ => Complex.exp ((-(ζ + 1 / (τd : ℂ))) * (s : ℂ)))
      (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hreA 0
  have eB : IntegrableOn
      (fun s : ℝ => Complex.exp ((-(ζ + 1 / (τd : ℂ) + 1 / (τr : ℂ))) * (s : ℂ)))
      (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hreB 0
  have hfun : (fun s : ℝ => Complex.exp (-ζ * (s : ℂ)) * (spikeKernel τr τd s : ℂ))
      = (fun s : ℝ => Complex.exp ((-(ζ + 1 / (τd : ℂ))) * (s : ℂ)) -
        Complex.exp ((-(ζ + 1 / (τd : ℂ) + 1 / (τr : ℂ))) * (s : ℂ))) := by
    funext s
    have eAe : (-(ζ + 1 / (τd : ℂ))) * (s : ℂ) = -ζ * (s : ℂ) + ((-s / τd : ℝ) : ℂ) := by
      push_cast
      ring
    have eBe : (-(ζ + 1 / (τd : ℂ) + 1 / (τr : ℂ))) * (s : ℂ)
        = -ζ * (s : ℂ) + ((-s / τd : ℝ) : ℂ) + ((-s / τr : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [spikeKernel, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      ← Complex.ofReal_exp, eAe, eBe, Complex.exp_add]
    ring
  have hIoi : IntegrableOn
      (fun s : ℝ => Complex.exp (-ζ * (s : ℂ)) * (spikeKernel τr τd s : ℂ)) (Set.Ioi 0) := by
    rw [hfun]
    exact eA.sub eB
  have hIci : IntegrableOn
      (fun s : ℝ => Complex.exp (-ζ * (s : ℂ)) * (spikeKernel τr τd s : ℂ)) (Set.Ici 0) :=
    hIoi.congr_set_ae (Ioi_ae_eq_Ici' (measure_singleton _)).symm
  refine ⟨hIci, ?_⟩
  unfold laplaceResponse
  rw [integral_Ici_eq_integral_Ioi, hfun, integral_sub eA eB,
    integral_exp_mul_complex_Ioi hreA 0, integral_exp_mul_complex_Ioi hreB 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div_neg_eq, neg_div_neg_eq]

private theorem lowpass_part (τr τd : ℝ) (hτr : 0 < τr) (hτd : 0 < τd) :
    AntitoneOn (fun ω : ℝ => ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖)
      (Set.Ici 0) ∧
    Tendsto (fun ω : ℝ => ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖)
      atTop (nhds 0) := by
  have h1τd : (0 : ℝ) < 1 / τd := one_div_pos.mpr hτd
  have h1τr : (0 : ℝ) < 1 / τr := one_div_pos.mpr hτr
  have hcastτd : (1 : ℂ) / (τd : ℂ) = ((1 / τd : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
  have hcastτr : (1 : ℂ) / (τr : ℂ) = ((1 / τr : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
  have hζω : ∀ ω : ℝ, -1 / τd < (((ω : ℂ) * Complex.I)).re := by
    intro ω
    have hre : (((ω : ℂ) * Complex.I)).re = 0 := by simp
    rw [hre, neg_div]
    linarith [h1τd]
  have hL : ∀ ω : ℝ, laplaceResponse τr τd ((ω : ℂ) * Complex.I)
      = 1 / ((ω : ℂ) * Complex.I + 1 / (τd : ℂ)) -
        1 / ((ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ)) :=
    fun ω => (laplace_part τr τd hτr hτd _ (hζω ω)).2
  have hnormA : ∀ ω : ℝ, ‖(ω : ℂ) * Complex.I + 1 / (τd : ℂ)‖ ^ 2
      = (1 / τd) ^ 2 + ω ^ 2 := by
    intro ω
    rw [hcastτd, add_comm ((ω : ℂ) * Complex.I), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add_mul_I]
  have hnormB : ∀ ω : ℝ, ‖(ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ)‖ ^ 2
      = (1 / τd + 1 / τr) ^ 2 + ω ^ 2 := by
    intro ω
    rw [hcastτd, hcastτr, add_assoc ((ω : ℂ) * Complex.I), ← Complex.ofReal_add,
      add_comm ((ω : ℂ) * Complex.I), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add_mul_I]
  have hA : ∀ ω : ℝ, (ω : ℂ) * Complex.I + 1 / (τd : ℂ) ≠ 0 := by
    intro ω hcon
    have hpos : (0 : ℝ) < (1 / τd) ^ 2 + ω ^ 2 :=
      add_pos_of_pos_of_nonneg (pow_pos h1τd 2) (sq_nonneg ω)
    rw [← hnormA ω, hcon, norm_zero] at hpos
    norm_num at hpos
  have hB : ∀ ω : ℝ, (ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ) ≠ 0 := by
    intro ω hcon
    have hpos : (0 : ℝ) < (1 / τd + 1 / τr) ^ 2 + ω ^ 2 :=
      add_pos_of_pos_of_nonneg (pow_pos (add_pos h1τd h1τr) 2) (sq_nonneg ω)
    rw [← hnormB ω, hcon, norm_zero] at hpos
    norm_num at hpos
  have hfrac : ∀ ω : ℝ, 1 / ((ω : ℂ) * Complex.I + 1 / (τd : ℂ)) -
        1 / ((ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ))
      = (1 / (τr : ℂ)) /
        (((ω : ℂ) * Complex.I + 1 / (τd : ℂ)) *
          ((ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ))) := by
    intro ω
    have hAω := hA ω
    have hBω := hB ω
    have hAB : ((ω : ℂ) * Complex.I + 1 / (τd : ℂ)) *
        ((ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ)) ≠ 0 :=
      mul_ne_zero hAω hBω
    have e1 : (1 / ((ω : ℂ) * Complex.I + 1 / (τd : ℂ))) *
        (((ω : ℂ) * Complex.I + 1 / (τd : ℂ)) *
          ((ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ)))
        = ((ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hAω, one_mul]
    have e2 : (1 / ((ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ))) *
        (((ω : ℂ) * Complex.I + 1 / (τd : ℂ)) *
          ((ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ)))
        = ((ω : ℂ) * Complex.I + 1 / (τd : ℂ)) := by
      rw [mul_comm ((ω : ℂ) * Complex.I + 1 / (τd : ℂ)), ← mul_assoc,
        div_mul_cancel₀ _ hBω, one_mul]
    rw [eq_div_iff hAB, sub_mul, e1, e2]
    ring
  have hF : ∀ ω : ℝ, ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖
      = (1 / τr) / (‖(ω : ℂ) * Complex.I + 1 / (τd : ℂ)‖ *
        ‖(ω : ℂ) * Complex.I + 1 / (τd : ℂ) + 1 / (τr : ℂ)‖) := by
    intro ω
    rw [hL ω, hfrac ω, norm_div, norm_mul]
    congr 1
    rw [hcastτr]
    exact Complex.norm_of_nonneg h1τr.le
  have hFsq : ∀ ω : ℝ, (‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖) ^ 2
      = (1 / τr) ^ 2 / (((1 / τd) ^ 2 + ω ^ 2) * ((1 / τd + 1 / τr) ^ 2 + ω ^ 2)) := by
    intro ω
    rw [hF ω, div_pow, mul_pow, hnormA ω, hnormB ω]
  have hDpos : ∀ ω : ℝ, (0 : ℝ) < ((1 / τd) ^ 2 + ω ^ 2) * ((1 / τd + 1 / τr) ^ 2 + ω ^ 2) := by
    intro ω
    apply mul_pos
    · exact add_pos_of_pos_of_nonneg (pow_pos h1τd 2) (sq_nonneg ω)
    · exact add_pos_of_pos_of_nonneg (pow_pos (add_pos h1τd h1τr) 2) (sq_nonneg ω)
  have hanti : AntitoneOn (fun ω : ℝ => ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖)
      (Set.Ici 0) := by
    intro x hx y hy hxy
    dsimp only
    rw [Set.mem_Ici] at hx hy
    have hsq2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    have hle : ((1 / τd) ^ 2 + x ^ 2) * ((1 / τd + 1 / τr) ^ 2 + x ^ 2)
        ≤ ((1 / τd) ^ 2 + y ^ 2) * ((1 / τd + 1 / τr) ^ 2 + y ^ 2) := by
      apply mul_le_mul _ _ _ _
      · gcongr
      · gcongr
      · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsq : (‖laplaceResponse τr τd ((y : ℂ) * Complex.I)‖) ^ 2
        ≤ (‖laplaceResponse τr τd ((x : ℂ) * Complex.I)‖) ^ 2 := by
      rw [hFsq y, hFsq x]
      gcongr
    have hFx : (0 : ℝ) ≤ ‖laplaceResponse τr τd ((x : ℂ) * Complex.I)‖ := norm_nonneg _
    have hFy : (0 : ℝ) ≤ ‖laplaceResponse τr τd ((y : ℂ) * Complex.I)‖ := norm_nonneg _
    exact (pow_le_pow_iff_left₀ hFy hFx two_ne_zero).mp hsq
  have hlim : Tendsto (fun ω : ℝ => ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖)
      atTop (nhds 0) := by
    have hg0 : Tendsto (fun ω : ℝ => (1 / τr) / ω ^ 2) atTop (nhds 0) := by
      simp only [div_eq_mul_inv]
      have hpow2 : Tendsto (fun ω : ℝ => ω ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have hpow := hpow2.inv_tendsto_atTop
      have hmul := Filter.Tendsto.const_mul (1 / τr) hpow
      simpa [Pi.inv_apply] using hmul
    have hbound : ∀ᶠ ω : ℝ in atTop,
        ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖ ≤ (1 / τr) / ω ^ 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω hω
      have hω0 : (0 : ℝ) < ω := lt_of_lt_of_le zero_lt_one hω
      have hDle : (ω ^ 2) ^ 2
          ≤ ((1 / τd) ^ 2 + ω ^ 2) * ((1 / τd + 1 / τr) ^ 2 + ω ^ 2) := by
        rw [pow_two ((ω ^ 2))]
        apply mul_le_mul _ _ _ _
        · exact le_add_of_nonneg_left (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
        · exact sq_nonneg _
        · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hsq_le : (‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖) ^ 2
          ≤ ((1 / τr) / ω ^ 2) ^ 2 := by
        have hpow : ((1 / τr) / ω ^ 2) ^ 2 = (1 / τr) ^ 2 / (ω ^ 2) ^ 2 := by
          rw [div_pow]
        rw [hFsq ω, hpow]
        gcongr
      have hFnn : (0 : ℝ) ≤ ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖ := norm_nonneg _
      have hgnn : (0 : ℝ) ≤ (1 / τr) / ω ^ 2 := div_nonneg h1τr.le (sq_nonneg _)
      exact (pow_le_pow_iff_left₀ hFnn hgnn two_ne_zero).mp hsq_le
    exact squeeze_zero' (Eventually.of_forall fun ω => norm_nonneg _) hbound hg0
  exact ⟨hanti, hlim⟩

/-- The double-exponential sigmoid spike-to-fluorescence forward model, with rise and decay times
`τr > 0` and `τd > 0`: sum the responses of strictly earlier indexed spikes, add internal Gaussian
noise, rectify at zero, apply the sigmoid, and add external Gaussian noise. Its single-spike
response peaks at `τr * log (1 + τd / τr)` and has the unilateral Laplace transform
`1 / (ζ + 1 / τd) - 1 / (ζ + 1 / τd + 1 / τr)`. Here low-pass means
that the magnitude at `ζ = ω * I` is nonincreasing for `ω ≥ 0` and tends to zero as `ω → ∞`.
The Hill alternative replaces the sigmoid response by `Fmax * c ^ n / (c ^ n + Kd)`.

Summability makes the spike sum convergent without restricting to finite trains; finite indexed
trains satisfy this condition automatically. The Laplace convergence domain is
`ζ.re > -1 / τd`. These are mathematical well-definedness conditions for the displayed sums and
integrals. The noise assumptions specify only marginal laws, with nonnegative standard deviations
and possibly zero variance; they impose no independence or temporal covariance. Real powers are
used for the Hill exponent, on the nonnegative calcium values produced by rectification.

Source: Z. Wei, B. J. Lin, T. W. Chen, K. Daie, K. Svoboda, and S. Druckmann,
"A comparison of neuronal population dynamics measured with calcium imaging and
electrophysiology", PLoS Computational Biology 16:e1008198 (2020), Methods, spike-to-fluorescence
model, equations (1) and (2), https://doi.org/10.1371/journal.pcbi.1008198. -/
public theorem doubleExponentialSigmoid_model {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (spikeTime : ι → ℝ)
    (τr τd : ℝ) (hτr : 0 < τr) (hτd : 0 < τd)
    (Fm k cHalf Fmax n Kd : ℝ) (σi σe : ℝ≥0)
    (internalNoise externalNoise : ℝ → Ω → ℝ)
    (hInternal : ∀ t : ℝ, HasLaw (internalNoise t) (gaussianReal 0 (σi ^ 2)) P)
    (hExternal : ∀ t : ℝ, HasLaw (externalNoise t) (gaussianReal 0 (σe ^ 2)) P)
    (hSpikes : ∀ t : ℝ, Summable (fun j : {j : ι // spikeTime j < t} =>
      spikeKernel τr τd (t - spikeTime j))) :
    (∀ (t : ℝ) (ω : Ω), calcium spikeTime τr τd internalNoise t ω =
      max 0 ((∑' j : {j : ι // spikeTime j < t},
        Real.exp (-(t - spikeTime j) / τd) *
          (1 - Real.exp (-(t - spikeTime j) / τr))) + internalNoise t ω)) ∧
    (∀ (t : ℝ) (ω : Ω), fluorescence spikeTime τr τd Fm k cHalf
      internalNoise externalNoise t ω =
        Fm / (1 + Real.exp (-k *
          (calcium spikeTime τr τd internalNoise t ω - cHalf))) + externalNoise t ω) ∧
    (0 ≤ peakTime τr τd ∧ ∀ s : ℝ, 0 ≤ s →
      spikeKernel τr τd s ≤ spikeKernel τr τd (peakTime τr τd)) ∧
    (∀ ζ : ℂ, -1 / τd < ζ.re →
      IntegrableOn (fun s : ℝ =>
        Complex.exp (-ζ * (s : ℂ)) * (spikeKernel τr τd s : ℂ)) (Set.Ici 0) ∧
      laplaceResponse τr τd ζ =
        1 / (ζ + 1 / (τd : ℂ)) - 1 / (ζ + 1 / (τd : ℂ) + 1 / (τr : ℂ))) ∧
    (AntitoneOn (fun ω : ℝ => ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖)
      (Set.Ici 0) ∧
      Tendsto (fun ω : ℝ => ‖laplaceResponse τr τd ((ω : ℂ) * Complex.I)‖)
        atTop (nhds 0)) ∧
    (∀ (t : ℝ) (ω : Ω), hillFluorescence spikeTime τr τd Fmax n Kd
      internalNoise externalNoise t ω =
        Fmax * (calcium spikeTime τr τd internalNoise t ω) ^ n /
          ((calcium spikeTime τr τd internalNoise t ω) ^ n + Kd) + externalNoise t ω) := by
  -- The noise laws and spike summability are interface hypotheses; the six facts below are
  -- definitional unfoldings and analytic properties of the kernel.
  have _ := hInternal
  have _ := hExternal
  have _ := hSpikes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω
    simp only [calcium, spikeKernel]
  · intro t ω
    simp only [fluorescence, Real.sigmoid_def, neg_mul, div_eq_mul_inv]
  · exact ⟨peakTime_nonneg τr τd hτr hτd, spikeKernel_le_peak τr τd hτr hτd⟩
  · exact fun ζ hζ => laplace_part τr τd hτr hτd ζ hζ
  · exact lowpass_part τr τd hτr hτd
  · intro t ω
    simp only [hillFluorescence, hillResponse]

end WantedExt.Biology.DoubleExponentialSigmoidWanted
