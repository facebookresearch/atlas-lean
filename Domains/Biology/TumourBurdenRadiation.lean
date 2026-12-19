/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals


/-!
# Tumour burden under exponentially decaying radiation kill

A tumour of size `x(t) > 0` grows exponentially at net rate `p₁ > 0` and is
killed by a permanently implanted radioactive source whose dose rate decays
exponentially with decay constant `lam > 0`, with kill coefficient `s₁ ≥ 0`
and no immune response. For iodine-125 (half-life `59.4` days),
`lam = ln 2 / 59.4` per day; the implanted seeds are sealed and do not leave
the tumour, so the dose rate follows the isotope decay law. The tumour obeys
`dx/dt = (p₁ - s₁ e^{-lam t}) x` with `x(0) = x₀ > 0` for `t ≥ 0`, whose
unique solution on `[0, ∞)` is
`x(t) = x₀ exp(p₁ t - s₁/lam (1 - e^{-lam t}))`. Hence `log x` is convex on
`[0, ∞)` (strictly when `s₁ > 0`); the tumour never shrinks if `s₁ ≤ p₁` and
otherwise falls then rises about `t* = log(s₁/p₁)/lam` with no interior local
maximum; the total log-kill `∫₀^∞ s₁ e^{-lam t} = s₁/lam` is finite with
`x(t) e^{-p₁ t} → x₀ e^{-s₁/lam}`; and with `p₁ > 0` the tumour eventually
regrows without another mechanism of control.

Source: Y. Yamamoto et al., "Tumour and immune cell dynamics explain the PSA
bounce after prostate cancer brachytherapy", British Journal of Cancer (2016),
https://doi.org/10.1038/bjc.2016.171, Materials and methods, "Mathematical
modelling", Equation (1a).
-/

@[expose] public section

namespace WantedExt.Biology.TumourBurdenRadiationWanted

open MeasureTheory Filter Topology Set

/-- Net per-capita growth rate `p₁ - s₁ e^{-lam t}` at time `t`: exponential
growth at `p₁` minus radiation kill with exponentially decaying dose rate. -/
noncomputable def rate (p1 s1 lam : ℝ) (t : ℝ) : ℝ :=
  p1 - s1 * Real.exp (-lam * t)

/-- Log-burden `p₁ t - s₁/lam (1 - e^{-lam t})`, with `s₁/0 = 0`: the exponent of the
explicit burden. -/
noncomputable def logBurden (p1 s1 lam : ℝ) (t : ℝ) : ℝ :=
  p1 * t - s1 / lam * (1 - Real.exp (-lam * t))

/-- Explicit tumour burden `x₀ exp(p₁ t - s₁/lam (1 - e^{-lam t}))`, that is,
`x₀ exp(logBurden)`. For `p₁ > 0`, `lam > 0`, `s₁ ≥ 0` and `x₀ > 0`,
`tumour_burden_exponential_kill` states (not proved here) that it is the unique solution of
the radiation-kill equation on `[0, ∞)` with `x(0) = x₀`. -/
noncomputable def burden (p1 s1 lam x0 : ℝ) (t : ℝ) : ℝ :=
  x0 * Real.exp (logBurden p1 s1 lam t)

/-- Nadir time `log(s₁/p₁)/lam`, with `x/0 = 0` and `log` extended by `log 0 = 0` and
`log x = log |x|`. For `p₁ > 0`, `lam > 0` and `p₁ < s₁`, `tumour_burden_exponential_kill`
states (not proved here) that the tumour attains its minimum there. -/
noncomputable def tStar (p1 s1 lam : ℝ) : ℝ :=
  Real.log (s1 / p1) / lam

private lemma logBurden_deriv (p1 s1 lam t : ℝ) (hlam : 0 < lam) :
    HasDerivAt (logBurden p1 s1 lam) (rate p1 s1 lam t) t := by
  have he := ((hasDerivAt_id t).const_mul (-lam)).exp
  convert ((hasDerivAt_id t).const_mul p1).sub
    (((hasDerivAt_const t (1 : ℝ)).sub he).const_mul (s1 / lam)) using 1
  · rfl
  · dsimp [rate]
    field_simp
    ring

private lemma rate_deriv (p1 s1 lam t : ℝ) :
    HasDerivAt (rate p1 s1 lam) (s1 * lam * Real.exp (-lam * t)) t := by
  have he := ((hasDerivAt_id t).const_mul (-lam)).exp
  convert (hasDerivAt_const t p1).sub (he.const_mul s1) using 1
  · ext u
    simp [rate, neg_mul]
  · simp only [id_eq, neg_mul]
    ring

private lemma burden_deriv (p1 s1 lam x0 t : ℝ) (hlam : 0 < lam) :
    HasDerivAt (burden p1 s1 lam x0)
      (rate p1 s1 lam t * burden p1 s1 lam x0 t) t := by
  convert ((logBurden_deriv p1 s1 lam t hlam).exp.const_mul x0) using 1
  · rfl
  · simp only [burden]
    ring

private lemma burden_initial (p1 s1 lam x0 : ℝ) : burden p1 s1 lam x0 0 = x0 := by
  simp [burden, logBurden]

private lemma burden_positive (p1 s1 lam x0 t : ℝ) (hx0 : 0 < x0) :
    0 < burden p1 s1 lam x0 t :=
  mul_pos hx0 (Real.exp_pos _)

private lemma solution_eq (p1 s1 lam x0 : ℝ) (hlam : 0 < lam) (x : ℝ → ℝ)
    (hx0_eq : x 0 = x0)
    (hODE : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (rate p1 s1 lam t * x t) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), x t = burden p1 s1 lam x0 t := by
  let f := fun t => x t * Real.exp (-logBurden p1 s1 lam t)
  have hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) t := by
    intro t ht
    convert (hODE t ht).mul
      ((logBurden_deriv p1 s1 lam t hlam).neg.exp.hasDerivWithinAt) using 1
    dsimp [f]
    ring
  intro t ht
  have hc : ContinuousOn f (Icc 0 t) := fun u hu =>
    (hf u hu.1).continuousWithinAt.mono (fun v hv => hv.1)
  have hz : ∀ u ∈ Ico 0 t, HasDerivWithinAt f 0 (Ici u) u := fun u hu =>
    (hf u hu.1).mono (Ici_subset_Ici.mpr hu.1)
  have hconst := constant_of_has_deriv_right_zero hc hz t ⟨ht, le_rfl⟩
  have hval : x t * Real.exp (-logBurden p1 s1 lam t) = x0 := by
    simpa [f, logBurden, hx0_eq] using hconst
  calc
    x t = (x t * Real.exp (-logBurden p1 s1 lam t)) *
        Real.exp (logBurden p1 s1 lam t) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ = burden p1 s1 lam x0 t := by rw [hval]; rfl

private lemma log_burden (p1 s1 lam x0 t : ℝ) (hx0 : 0 < x0) :
    Real.log (burden p1 s1 lam x0 t) = Real.log x0 + logBurden p1 s1 lam t := by
  rw [burden, Real.log_mul hx0.ne' (Real.exp_ne_zero _), Real.log_exp]

private lemma rate_monotone (p1 s1 lam : ℝ) (hlam : 0 < lam) (hs1 : 0 ≤ s1) :
    Monotone (rate p1 s1 lam) := by
  intro a b hab
  have he : Real.exp (-lam * b) ≤ Real.exp (-lam * a) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr hlam.le))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left he hs1) p1

private lemma rate_strictMono (p1 s1 lam : ℝ) (hlam : 0 < lam) (hs1 : 0 < s1) :
    StrictMono (rate p1 s1 lam) := by
  intro a b hab
  have he : Real.exp (-lam * b) < Real.exp (-lam * a) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_neg_of_pos hlam))
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left he hs1) p1

private lemma star_properties (p1 s1 lam : ℝ) (hp1 : 0 < p1) (hlam : 0 < lam)
    (hps : p1 < s1) :
    0 < tStar p1 s1 lam ∧ Real.exp (-lam * tStar p1 s1 lam) = p1 / s1 ∧
      rate p1 s1 lam (tStar p1 s1 lam) = 0 := by
  have hs1 : 0 < s1 := hp1.trans hps
  have hratio : 1 < s1 / p1 := (lt_div_iff₀ hp1).mpr (by simpa using hps)
  have ht : 0 < tStar p1 s1 lam := div_pos (Real.log_pos hratio) hlam
  have he : Real.exp (-lam * tStar p1 s1 lam) = p1 / s1 := by
    have harg : -lam * tStar p1 s1 lam = -Real.log (s1 / p1) := by
      dsimp [tStar]
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log (div_pos hs1 hp1), inv_div]
  refine ⟨ht, he, ?_⟩
  dsimp [rate]
  rw [he]
  field_simp
  ring

private lemma log_burden_convex (p1 s1 lam x0 : ℝ) (hlam : 0 < lam)
    (hs1 : 0 ≤ s1) (hx0 : 0 < x0) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t => Real.log (burden p1 s1 lam x0 t)) ∧
      (0 < s1 → StrictConvexOn ℝ (Ici (0 : ℝ))
        (fun t => Real.log (burden p1 s1 lam x0 t))) := by
  let f := fun t => Real.log x0 + logBurden p1 s1 lam t
  have hf : ∀ t, HasDerivAt f (rate p1 s1 lam t) t := fun t =>
    (logBurden_deriv p1 s1 lam t hlam).const_add (Real.log x0)
  have hd : deriv f = rate p1 s1 lam := funext (fun t => (hf t).deriv)
  have hdiff : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have hcont : Continuous f := hdiff.continuous
  have heq : EqOn f (fun t => Real.log (burden p1 s1 lam x0 t)) (Ici 0) :=
    fun t _ => (log_burden p1 s1 lam x0 t hx0).symm
  constructor
  · apply ConvexOn.congr (f := f) _ heq
    apply MonotoneOn.convexOn_of_deriv (convex_Ici 0) hcont.continuousOn
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    rw [hd]
    exact (rate_monotone p1 s1 lam hlam hs1).monotoneOn _
  · intro hs
    apply StrictConvexOn.congr (f := f) _ heq
    apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hcont.continuousOn
    rw [hd]
    exact (rate_strictMono p1 s1 lam hlam hs).strictMonoOn _

private lemma burden_monotone (p1 s1 lam x0 : ℝ) (hlam : 0 < lam)
    (hs1 : 0 ≤ s1) (hx0 : 0 < x0) (hsp : s1 ≤ p1) :
    MonotoneOn (burden p1 s1 lam x0) (Ici (0 : ℝ)) := by
  have hf := burden_deriv p1 s1 lam x0
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hf t hlam).continuousAt.continuousWithinAt)
    (fun t _ => (hf t hlam).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hf t hlam).deriv]
  apply mul_nonneg _ (burden_positive p1 s1 lam x0 t hx0).le
  have hnonneg : 0 ≤ t := interior_subset ht
  have he : Real.exp (-lam * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hnonneg)
  have hkill : s1 * Real.exp (-lam * t) ≤ p1 :=
    (mul_le_of_le_one_right hs1 he).trans hsp
  exact sub_nonneg.mpr hkill

private lemma burden_increase_after_zero (p1 s1 lam x0 a : ℝ) (hlam : 0 < lam)
    (hs1 : 0 < s1) (hx0 : 0 < x0) (ha : rate p1 s1 lam a = 0) :
    StrictMonoOn (burden p1 s1 lam x0) (Ici a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici a)
    (fun t _ => (burden_deriv p1 s1 lam x0 t hlam).continuousAt.continuousWithinAt)
  intro t ht
  have hat : a < t := by simpa only [interior_Ici, mem_Ioi] using ht
  rw [(burden_deriv p1 s1 lam x0 t hlam).deriv]
  apply mul_pos _ (burden_positive p1 s1 lam x0 t hx0)
  rw [← ha]
  exact rate_strictMono p1 s1 lam hlam hs1 hat

private lemma burden_nadir (p1 s1 lam x0 : ℝ) (hp1 : 0 < p1) (hlam : 0 < lam)
    (hx0 : 0 < x0) (hps : p1 < s1) :
    0 < tStar p1 s1 lam ∧
    StrictAntiOn (burden p1 s1 lam x0) (Icc 0 (tStar p1 s1 lam)) ∧
    StrictMonoOn (burden p1 s1 lam x0) (Ici (tStar p1 s1 lam)) ∧
    burden p1 s1 lam x0 (tStar p1 s1 lam) =
      x0 * Real.exp (p1 * tStar p1 s1 lam - (s1 - p1) / lam) := by
  obtain ⟨ht, he, hz⟩ := star_properties p1 s1 lam hp1 hlam hps
  have hs1 : 0 < s1 := hp1.trans hps
  refine ⟨ht, ?_, burden_increase_after_zero p1 s1 lam x0 _ hlam hs1 hx0 hz, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc 0 (tStar p1 s1 lam))
      (fun t _ => (burden_deriv p1 s1 lam x0 t hlam).continuousAt.continuousWithinAt)
    intro t hmem
    have hlt : t < tStar p1 s1 lam := by
      rw [interior_Icc] at hmem
      exact hmem.2
    rw [(burden_deriv p1 s1 lam x0 t hlam).deriv]
    apply mul_neg_of_neg_of_pos _ (burden_positive p1 s1 lam x0 t hx0)
    rw [← hz]
    exact rate_strictMono p1 s1 lam hlam hs1 hlt
  · simp only [burden, logBurden, he]
    congr 2
    field_simp

private lemma burden_no_local_max (p1 s1 lam x0 t : ℝ) (hp1 : 0 < p1)
    (hlam : 0 < lam) (hs1 : 0 ≤ s1) (hx0 : 0 < x0) :
    ¬ IsLocalMax (burden p1 s1 lam x0) t := by
  intro hmax
  have hz : rate p1 s1 lam t = 0 :=
    (mul_eq_zero.mp (hmax.hasDerivAt_eq_zero
      (burden_deriv p1 s1 lam x0 t hlam))).resolve_right
        (burden_positive p1 s1 lam x0 t hx0).ne'
  have hs : 0 < s1 := by
    by_contra h
    have hs0 : s1 = 0 := le_antisymm (not_lt.mp h) hs1
    exact hp1.ne' (by simpa [rate, hs0] using hz)
  have hmono := burden_increase_after_zero p1 s1 lam x0 t hlam hs hx0 hz
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp hmax
  have hdist : dist (t + ε / 2) t < ε := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  have hgt : t < t + ε / 2 := by linarith
  exact (not_lt_of_ge (hbound hdist)) (hmono le_rfl hgt.le hgt)

private lemma radiation_integral (s1 lam : ℝ) (hlam : 0 < lam) :
    IntegrableOn (fun t => s1 * Real.exp (-lam * t)) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), s1 * Real.exp (-lam * t)) = s1 / lam := by
  constructor
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).const_mul s1
  · rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hlam)]
    simp
    ring

private lemma burden_limits (p1 s1 lam x0 : ℝ) (hp1 : 0 < p1) (hlam : 0 < lam)
    (hx0 : 0 < x0) :
    Tendsto (fun t => burden p1 s1 lam x0 t * Real.exp (-p1 * t)) atTop
      (𝓝 (x0 * Real.exp (-s1 / lam))) ∧
    Tendsto (burden p1 s1 lam x0) atTop atTop := by
  have hdecay : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hlam)
  have hkill : Tendsto (fun t => -(s1 / lam * (1 - Real.exp (-lam * t)))) atTop
      (𝓝 (-s1 / lam)) := by
    convert ((tendsto_const_nhds.sub hdecay).const_mul (s1 / lam)).neg using 1
    simp [neg_div]
  have hscaled : Tendsto (fun t => burden p1 s1 lam x0 t * Real.exp (-p1 * t)) atTop
      (𝓝 (x0 * Real.exp (-s1 / lam))) := by
    have hekill := Real.continuous_exp.continuousAt.tendsto.comp hkill
    convert hekill.const_mul x0 using 1
    ext t
    simp only [burden, logBurden, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hgrowth : Tendsto (logBurden p1 s1 lam) atTop atTop := by
    exact (tendsto_id.const_mul_atTop hp1).atTop_add hkill
  exact ⟨hscaled, (Real.tendsto_exp_atTop.comp hgrowth).const_mul_atTop hx0⟩

/-- **Tumour burden under exponentially decaying radiation kill.** Let `p₁ > 0`,
`lam > 0`, `s₁ ≥ 0` and `x₀ > 0`, and let `x` satisfy `x(0) = x₀` and
`dx/dt = (p₁ - s₁ e^{-lam t}) x` on `[0, ∞)`. Then `x` equals the explicit
burden `x₀ exp(p₁ t - s₁/lam (1 - e^{-lam t}))` on `[0, ∞)`; `log x` is convex
on `[0, ∞)`, strictly when `s₁ > 0`, with second derivative
`s₁ lam e^{-lam t} ≥ 0`; `x` is monotone on `[0, ∞)` if `s₁ ≤ p₁`, and if
`p₁ < s₁` it strictly falls on `[0, t*]`, strictly rises on `[t*, ∞)` and
attains `x₀ exp(p₁ t* - (s₁ - p₁)/lam)` at `t* = log(s₁/p₁)/lam`; `x` has no
interior local maximum; the total log-kill is finite with
`∫₀^∞ s₁ e^{-lam t} = s₁/lam`; `x(t) e^{-p₁ t} → x₀ e^{-s₁/lam}`; and `x → ∞`.

For iodine-125 the decay constant is `lam = ln 2 / 59.4` per day; the theorem
is stated for general `lam > 0`. Uniqueness on `[0, ∞)` is the instance of
global existence and uniqueness for homogeneous linear ODEs
(`ODE.existsUnique_hasDerivAt_eq_continuousLinearMap`) for this rate.

Source: Y. Yamamoto et al., British Journal of Cancer (2016),
https://doi.org/10.1038/bjc.2016.171, Equation (1a). -/
public theorem tumour_burden_exponential_kill
    (p1 s1 lam x0 : ℝ) (hp1 : 0 < p1) (hlam : 0 < lam) (hs1 : 0 ≤ s1)
    (hx0 : 0 < x0) (x : ℝ → ℝ) (hx0_eq : x 0 = x0)
    (hODE : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (rate p1 s1 lam t * x t) (Ici 0) t) :
    (burden p1 s1 lam x0 0 = x0 ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (burden p1 s1 lam x0)
        (rate p1 s1 lam t * burden p1 s1 lam x0 t) (Ici 0) t) ∧
    (∀ t ∈ Ici (0 : ℝ), x t = burden p1 s1 lam x0 t) ∧
    (∀ t ∈ Ici (0 : ℝ), 0 < x t) ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => Real.log (x u))
      (rate p1 s1 lam t) (Ici 0) t) ∧
    (∀ t : ℝ, HasDerivAt (rate p1 s1 lam)
      (s1 * lam * Real.exp (-lam * t)) t) ∧
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t => Real.log (x t)) ∧
    (0 < s1 → StrictConvexOn ℝ (Ici (0 : ℝ)) (fun t => Real.log (x t))) ∧
    (s1 ≤ p1 → MonotoneOn x (Ici (0 : ℝ))) ∧
    (p1 < s1 →
      0 < tStar p1 s1 lam ∧
      StrictAntiOn x (Icc 0 (tStar p1 s1 lam)) ∧
      StrictMonoOn x (Ici (tStar p1 s1 lam)) ∧
      x (tStar p1 s1 lam) =
        x0 * Real.exp (p1 * tStar p1 s1 lam - (s1 - p1) / lam)) ∧
    (∀ t : ℝ, 0 < t → ¬ IsLocalMax x t) ∧
    IntegrableOn (fun t => s1 * Real.exp (-lam * t)) (Ioi (0 : ℝ)) ∧
    ((∫ t in Ioi (0 : ℝ), s1 * Real.exp (-lam * t)) = s1 / lam) ∧
    Tendsto (fun t => x t * Real.exp (-p1 * t)) atTop
      (𝓝 (x0 * Real.exp (-s1 / lam))) ∧
    Tendsto x atTop atTop
    := by
  have heq := solution_eq p1 s1 lam x0 hlam x hx0_eq hODE
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < x t := by
    intro t ht
    rw [heq t ht]
    exact burden_positive p1 s1 lam x0 t hx0
  have hlog : ∀ t ∈ Ici (0 : ℝ),
      Real.log (x t) = Real.log x0 + logBurden p1 s1 lam t := by
    intro t ht
    rw [heq t ht]
    exact log_burden p1 s1 lam x0 t hx0
  have hlogeq : EqOn (fun t => Real.log (burden p1 s1 lam x0 t))
      (fun t => Real.log (x t)) (Ici 0) := fun t ht => congrArg Real.log (heq t ht).symm
  obtain ⟨hc, hsc⟩ := log_burden_convex p1 s1 lam x0 hlam hs1 hx0
  obtain ⟨hi, hiv⟩ := radiation_integral s1 lam hlam
  obtain ⟨hscaled, hinfty⟩ := burden_limits p1 s1 lam x0 hp1 hlam hx0
  refine ⟨⟨burden_initial p1 s1 lam x0, fun t _ =>
    (burden_deriv p1 s1 lam x0 t hlam).hasDerivWithinAt⟩,
    heq, hpos, ?_, fun t => rate_deriv p1 s1 lam t,
    hc.congr hlogeq, fun hs => (hsc hs).congr hlogeq, ?_, ?_, ?_, hi, hiv, ?_, ?_⟩
  · intro t ht
    exact ((logBurden_deriv p1 s1 lam t hlam).hasDerivWithinAt.const_add
      (Real.log x0)).congr_of_mem hlog ht
  · intro hsp a ha b hb hab
    rw [heq a ha, heq b hb]
    exact burden_monotone p1 s1 lam x0 hlam hs1 hx0 hsp ha hb hab
  · intro hps
    obtain ⟨ht, hanti, hmono, hval⟩ := burden_nadir p1 s1 lam x0 hp1 hlam hx0 hps
    refine ⟨ht, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      rw [heq a ha.1, heq b hb.1]
      exact hanti ha hb hab
    · intro a ha b hb hab
      rw [heq a (ht.le.trans ha), heq b (ht.le.trans hb)]
      exact hmono ha hb hab
    · rw [heq _ ht.le]
      exact hval
  · intro t ht hmax
    apply burden_no_local_max p1 s1 lam x0 t hp1 hlam hs1 hx0
    apply hmax.congr
    filter_upwards [Ici_mem_nhds ht] with u hu
    exact heq u hu
  · apply hscaled.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [heq t ht]
  · apply hinfty.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (heq t ht).symm

end WantedExt.Biology.TumourBurdenRadiationWanted
