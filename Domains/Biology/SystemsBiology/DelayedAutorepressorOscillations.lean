/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import MathlibExt.Analysis.Calculus.PeriodicWirtinger

/-!
# Linear modes and a nonlinear period bound for the delayed autorepressor

The period of the critical linear mode need not be a period of any nonconstant solution
of the nonlinear equation. We compare them for a feedback law with Hill exponent five.
-/

@[expose] public section

open Real Set MeasureTheory

namespace DelayedAutorepressor

/-- At a positive equilibrium `q` satisfying `q(1+qʰ)=α`, the derivative of `α/(1+xʰ)`
is `-h qʰ/(1+qʰ)`, for real `h`.

Sources: Likhoshvai, Golubyatnikov and Khlebodarova, “Limit cycles in models of circular gene
networks regulated by negative feedback loops” (2020), doi:10.1186/s12859-020-03598-z,
Eq. (1) for `h > 0`; the derivative formula for arbitrary real `h` is derived here. -/
theorem feedback_derivative {q α h : ℝ} (hq : 0 < q) (he : q * (1 + q ^ h) = α) :
    HasDerivAt (fun x : ℝ => α / (1 + x ^ h)) (-(h * q ^ h / (1 + q ^ h))) q := by
  have hn : 1 + q ^ h ≠ 0 := by positivity
  convert (hasDerivAt_const q α).div
    ((Real.hasDerivAt_rpow_const (p := h) (Or.inl hq.ne')).const_add 1) hn using 1
  rw [Real.rpow_sub_one hq.ne', ← he]
  field_simp
  ring

/-- For real delay `τ` and gain `w`, the complex exponential `exp(tλ)` solves the linear
feedback equation `y' = -y-w y(t-τ)` at all real times iff `λ+1 = -w exp(-τλ)`.

Sources: Likhoshvai, Golubyatnikov and Khlebodarova (2020), doi:10.1186/s12859-020-03598-z,
linearization of Eq. (1); characteristic equation derived here by substitution. -/
theorem linear_mode_iff (w τ : ℝ) (ζ : ℂ) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (s * ζ))
      (-Complex.exp (t * ζ) - w * Complex.exp ((t - τ : ℝ) * ζ)) t) ↔
      ζ + 1 = -(w : ℂ) * Complex.exp (-(τ * ζ)) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (s * ζ))
      (Complex.exp (t * ζ) * ζ) t := by
    simpa using (((hasDerivAt_id (t : ℂ)).mul_const ζ).cexp).comp_ofReal
  constructor
  · intro h
    have e := (hd 0).unique (h 0)
    simp at e
    linear_combination e
  · intro h t
    convert hd t using 1
    rw [Complex.ofReal_sub, sub_mul, sub_eq_add_neg ((t : ℂ) * ζ) _, Complex.exp_add]
    linear_combination -(Complex.exp (t * ζ)) * h

private theorem imaginary_parts (w τ v : ℝ) :
    ((v : ℂ) * Complex.I + 1 = -(w : ℂ) * Complex.exp (-(τ * (v * Complex.I)))) ↔
      1 = -w * cos (τ * v) ∧ v = w * sin (τ * v) := by
  rw [show -((τ : ℂ) * (v * Complex.I)) = ((-(τ * v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero,
    neg_zero, neg_neg, neg_mul, mul_neg]

private theorem critical_angles {w : ℝ} (hw : 1 < w) :
    let u := √(w ^ 2 - 1)
    0 < u ∧ cos (π - arctan u) = -(1 / w) ∧ sin (π - arctan u) = u / w := by
  dsimp only
  have h : 0 < w ^ 2 - 1 := by nlinarith
  have he : √(1 + √(w ^ 2 - 1) ^ 2) = w := by
    rw [Real.sq_sqrt h.le, show 1 + (w ^ 2 - 1) = w ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  exact ⟨Real.sqrt_pos.2 h, by rw [cos_pi_sub, cos_arctan, he],
    by rw [sin_pi_sub, sin_arctan, he]⟩

/-- For feedback gain `w > 1`, put `u = √(w²−1)`. The least nonnegative delay `τ` for which
`λ + 1 = -w exp(-τ λ)` has a purely imaginary root of positive frequency is `(π−arctan u)/u`.
At that delay, `λ = iu` is a root.

Sources: Likhoshvai, Golubyatnikov and Khlebodarova (2020), doi:10.1186/s12859-020-03598-z,
section “Analysis of limit cycles in a model of the simplest autorepressilator”, after Eq. (1).
This is the imaginary-root threshold of the linearized equation. -/
theorem critical_delay {w : ℝ} (hw : 1 < w) :
    let u := √(w ^ 2 - 1)
    let τ₀ := (π - arctan u) / u
    (u : ℂ) * Complex.I + 1 = -(w : ℂ) * Complex.exp (-(τ₀ * (u * Complex.I))) ∧
      IsLeast {τ : ℝ | 0 ≤ τ ∧ ∃ v : ℝ, 0 < v ∧
        (v : ℂ) * Complex.I + 1 = -(w : ℂ) * Complex.exp (-(τ * (v * Complex.I)))} τ₀ := by
  let u := √(w ^ 2 - 1)
  change _ ∧ IsLeast _ ((π - arctan u) / u)
  obtain ⟨hu, hc, hs⟩ := critical_angles hw
  change 0 < u at hu
  change cos (π - arctan u) = _ at hc
  change sin (π - arctan u) = u / w at hs
  have ha : 0 < π - arctan u := by linarith [arctan_lt_pi_div_two u, pi_pos]
  have hroot := (imaginary_parts w ((π - arctan u) / u) u).2 (by
    rw [div_mul_cancel₀ _ hu.ne', hc, hs]
    constructor
    · field_simp
    · field_simp)
  refine ⟨hroot, ⟨(div_pos ha hu).le, u, hu, hroot⟩, ?_⟩
  rintro τ ⟨hτ, v, hv, hr⟩
  obtain ⟨hco, hsi⟩ := (imaginary_parts w τ v).1 hr
  have hsq : v ^ 2 = w ^ 2 - 1 := by
    have e := Real.sin_sq_add_cos_sq (τ * v)
    nlinarith only [congrArg (fun r : ℝ => r ^ 2) hco,
      congrArg (fun r : ℝ => r ^ 2) hsi, congrArg (fun r : ℝ => w ^ 2 * r) e]
  have hvu : u = v := by rw [show u = √(w ^ 2 - 1) from rfl, ← hsq, Real.sqrt_sq hv.le]
  subst v
  apply (div_le_iff₀ hu).2
  by_contra! hlt
  have hcmp := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hτ hu.le)
    (show π - arctan u ≤ π by linarith [arctan_nonneg.mpr hu.le]) hlt
  rw [hc] at hcmp
  have hco' : cos (τ * u) = -(1 / w) := by
    field_simp
    linarith
  linarith

/-- For `w > 1`, put `u = √(w²−1)` and `τ₀ = (π−arctan u)/u`. The mode `y(t) = cos(u t)`
satisfies `y'(t) = -y(t) - w y(t - τ₀)` for every real `t`. Its least positive period is `2π/u`.

Sources: Likhoshvai, Golubyatnikov and Khlebodarova (2020), doi:10.1186/s12859-020-03598-z,
Eq. (1) and the formula for the period at onset; asserted here for the linear mode only. -/
theorem critical_cosine_mode {w : ℝ} (hw : 1 < w) :
    let u := √(w ^ 2 - 1)
    let τ₀ := (π - arctan u) / u
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => cos (u * s))
      (-cos (u * t) - w * cos (u * (t - τ₀))) t) ∧
      IsLeast {P : ℝ | 0 < P ∧ Function.Periodic (fun t => cos (u * t)) P} (2 * π / u) := by
  let u := √(w ^ 2 - 1)
  obtain ⟨hu, hc, hs⟩ := critical_angles hw
  change 0 < u at hu
  change cos (π - arctan u) = _ at hc
  change sin (π - arctan u) = u / w at hs
  constructor
  · intro t
    convert (((hasDerivAt_id' t).const_mul u).cos) using 1
    change -cos (u * t) - w * cos (u * (t - (π - arctan u) / u)) = _
    rw [mul_sub, mul_div_cancel₀ _ hu.ne', cos_sub, hc, hs]
    field_simp
    ring
  · refine ⟨⟨div_pos (by positivity) hu, ?_⟩, ?_⟩
    · intro t
      change cos (u * (t + 2 * π / u)) = cos (u * t)
      rw [mul_add, mul_div_cancel₀ _ hu.ne', cos_add_two_pi]
    · rintro P ⟨hp, hP⟩
      apply (div_le_iff₀ hu).2
      by_contra! hlt
      have he : cos (u * P) = 1 := by simpa [u] using hP 0
      have hn := (cos_eq_one_iff_of_lt_of_lt (by nlinarith [pi_pos, mul_pos hu hp])
        (by linarith [mul_comm u P] : u * P < 2 * π)).1 he
      exact (mul_pos hu hp).ne' hn

private noncomputable def gain (v : ℝ) : ℝ := 5 / (3 + 2 * v ^ 5)

private noncomputable def gainSlope (v : ℝ) : ℝ := -(50 * v ^ 4) / (3 + 2 * v ^ 5) ^ 2

private theorem gain_deriv {v : ℝ} (hv : 0 ≤ v) : HasDerivAt gain (gainSlope v) v := by
  have h := (hasDerivAt_const v (5 : ℝ)).fun_div
    ((((hasDerivAt_id' v).fun_pow 5).const_mul 2).const_add 3)
    (show 3 + 2 * v ^ 5 ≠ 0 by positivity)
  unfold gain gainSlope
  apply h.congr_deriv
  norm_num
  ring

private theorem gainSlope_bound {v : ℝ} (hv : 0 ≤ v) :
    |gainSlope v| ≤ 2 ∧ (v ≠ 1 → |gainSlope v| < 2) := by
  have hden : 0 < 3 + 2 * v ^ 5 := by positivity
  have hid : 3 + 2 * v ^ 5 - 5 * v ^ 2 =
      (v - 1) ^ 2 * (2 * v ^ 3 + 4 * v ^ 2 + 6 * v + 3) := by ring
  have hpos : 0 < 2 * v ^ 3 + 4 * v ^ 2 + 6 * v + 3 := by positivity
  have hle : 5 * v ^ 2 ≤ 3 + 2 * v ^ 5 := by nlinarith [mul_nonneg (sq_nonneg (v - 1)) hpos.le]
  have hn : gainSlope v ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  rw [abs_of_nonpos hn, gainSlope, neg_div, neg_neg]
  constructor
  · apply (div_le_iff₀ (sq_pos_of_pos hden)).2
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 5 * v ^ 2) hle 2]
  · intro hv1
    have hs : 5 * v ^ 2 < 3 + 2 * v ^ 5 := by
      nlinarith only [hid, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hv1)) hpos]
    apply (div_lt_iff₀ (sq_pos_of_pos hden)).2
    nlinarith only [mul_pos (sub_pos.mpr hs) (show 0 < 3 + 2 * v ^ 5 + 5 * v ^ 2 by positivity)]

private theorem shift_integral {P : ℝ} {f : ℝ → ℝ} (h : Function.Periodic f P) (s : ℝ) :
    (∫ t in 0..P, f (t + s)) = ∫ t in 0..P, f t := by
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm P s] using h.intervalIntegral_add_eq s 0

private theorem normalized_bound {P τ : ℝ} {v : ℝ → ℝ} (hP : 0 < P)
    (hn : ∀ t, 0 ≤ v t) (hp : Function.Periodic v P) (hne : ∃ a b, v a ≠ v b)
    (hd : ∀ t, HasDerivAt v (gain (v (t - τ)) - v t) t) : 2 * π / √3 < P := by
  let z t := gain (v (t - τ)) - v t
  let k t := gainSlope (v t) * z t
  let dz t := k (t - τ) - z t
  have hv : Continuous v := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hzc : Continuous z := by
    dsimp [z, gain]
    exact (continuous_const.div (continuous_const.add (continuous_const.mul
      ((hv.comp (continuous_id.sub continuous_const)).pow 5))) (fun t => by
        dsimp; have := hn (t - τ); positivity)).sub hv
  have hkc : Continuous k := by
    dsimp [k, gainSlope]
    exact (((continuous_const.mul (hv.pow 4)).neg).div
      ((continuous_const.add (continuous_const.mul (hv.pow 5))).pow 2)
      (fun t => by dsimp; have := hn t; positivity)).mul hzc
  have hdc : Continuous dz := (hkc.comp (continuous_id.sub continuous_const)).sub hzc
  have hdz (t : ℝ) : HasDerivAt z (dz t) t := by
    have h := ((gain_deriv (hn (t - τ))).comp t
      (HasDerivAt.comp_sub_const t τ (hd (t - τ)))).sub (hd t)
    simpa only [z, dz, k, Function.comp_def, Pi.sub_def] using h
  have hzp : Function.Periodic z P := by
    intro t
    simp only [z, show t + P - τ = (t - τ) + P by ring, hp (t - τ), hp t]
  have hkp : Function.Periodic k P := fun t => by simp only [k, hp t, hzp t]
  have hmean : (∫ t in 0..P, z t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hzc.intervalIntegrable 0 P), show v P = v 0 by simpa using hp 0, sub_self]
  have hw := hzp.wirtinger_sq hP hdz hdc hmean
  -- The derivative of (v−1)³ detects a point where both v−1 and v' are nonzero.
  obtain ⟨s, hs, hz⟩ : ∃ s, v s ≠ 1 ∧ z s ≠ 0 := by
    by_contra! H
    have hcub (t : ℝ) : HasDerivAt (fun t => (v t - 1) ^ 3) 0 t := by
      convert ((hd t).sub_const 1).fun_pow 3 using 1
      by_cases h : v t = 1
      · simp [h]
      · change 0 = (3 : ℝ) * (v t - 1) ^ (3 - 1 : ℕ) * z t
        rw [H t h, mul_zero]
    obtain ⟨a, b, hab⟩ := hne
    have he := is_const_of_deriv_eq_zero (fun t => (hcub t).differentiableAt)
      (fun t => (hcub t).deriv) a b
    change (v a - 1) ^ 3 = (v b - 1) ^ 3 at he
    have : v a - 1 = v b - 1 := (show Odd 3 by decide).strictMono_pow.injective he
    exact hab (by linarith)
  have hsq (t : ℝ) : k t ^ 2 ≤ 4 * z t ^ 2 := by
    have h := (gainSlope_bound (hn t)).1
    have he := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at he
    dsimp [k]; rw [mul_pow]; nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (z t))]
  have hlt : k s ^ 2 < 4 * z s ^ 2 := by
    have h := (gainSlope_bound (hn s)).2 hs
    have he : gainSlope (v s) ^ 2 < 4 := by
      nlinarith [sq_abs (gainSlope (v s)), mul_pos (sub_pos.mpr h)
        (show 0 < 2 + |gainSlope (v s)| by positivity)]
    exact (mul_pow _ _ _).trans_lt (mul_lt_mul_of_pos_right he (sq_pos_of_ne_zero hz))
  have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hP
    (((hkc.comp (continuous_id.add continuous_const)).pow 2).continuousOn (s := Icc 0 P))
    ((continuous_const.mul ((hzc.comp (continuous_id.add continuous_const)).pow 2)).continuousOn)
    (fun t _ => hsq (t + s)) ⟨0, ⟨le_rfl, hP.le⟩, by simpa using hlt⟩
  have hK : Function.Periodic (fun t => k t ^ 2) P := fun t => congrArg (fun r : ℝ => r ^ 2) (hkp t)
  have hZ : Function.Periodic (fun t => 4 * z t ^ 2) P := fun t =>
    congrArg (fun r : ℝ => 4 * r ^ 2) (hzp t)
  change (∫ t in 0..P, k (t + s) ^ 2) < ∫ t in 0..P, 4 * z (t + s) ^ 2 at hstrict
  rw [shift_integral hK s, shift_integral hZ s, intervalIntegral.integral_const_mul] at hstrict
  have hzero : (∫ t in 0..P, 2 * z t * dz t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => z t ^ 2)
      (f' := fun t => 2 * z t * dz t)
      (fun t _ => by simpa using (hdz t).fun_pow 2)
      ((continuous_const.mul hzc |>.mul hdc).intervalIntegrable 0 P)]
    simp [show z P = z 0 by simpa using hzp 0]
  have hi : (∫ t in 0..P, k t ^ 2) = (∫ t in 0..P, dz t ^ 2) + ∫ t in 0..P, z t ^ 2 := by
    calc
      _ = ∫ t in 0..P, k (t + -τ) ^ 2 := (shift_integral hK (-τ)).symm
      _ = ∫ t in 0..P, ((dz t) ^ 2 + z t ^ 2) + 2 * z t * dz t := by
        apply intervalIntegral.integral_congr; intro t _
        change k (t + -τ) ^ 2 = (k (t - τ) - z t) ^ 2 + z t ^ 2 + 2 * z t * (k (t - τ) - z t)
        simp only [sub_eq_add_neg]; ring
      _ = _ := by
        rw [intervalIntegral.integral_add (f := fun t => dz t ^ 2 + z t ^ 2)
          (g := fun t => 2 * z t * dz t) (((hdc.pow 2).add (hzc.pow 2)).intervalIntegrable _ _)
          ((continuous_const.mul hzc |>.mul hdc).intervalIntegrable _ _), hzero, add_zero,
          intervalIntegral.integral_add (f := fun t => dz t ^ 2) (g := fun t => z t ^ 2)
            ((hdc.pow 2).intervalIntegrable _ _)
            ((hzc.pow 2).intervalIntegrable _ _)]
  have hZnn : 0 ≤ ∫ t in 0..P, z t ^ 2 :=
    intervalIntegral.integral_nonneg hP.le fun t _ => sq_nonneg _
  have hfreq : (2 * π / P) ^ 2 < 3 := by
    by_contra! H
    nlinarith only [mul_le_mul_of_nonneg_right H hZnn, hw, hstrict, hi]
  have hu := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hf : 2 * π / P < √3 := by nlinarith [Real.sqrt_nonneg 3]
  rw [div_lt_iff₀ hP] at hf
  exact (div_lt_iff₀ (by positivity)).2 (by linarith [mul_comm P (√3)])

/-- For `q = (2/3)^(1/5)`, Hill exponent five, and production rate `5q/3`, `q` is a positive
equilibrium. The gain there is two and the linearized angular frequency is `√3`.

Sources: Derived here by substitution into the equilibrium, gain and frequency formulas after
Eq. (1) of Likhoshvai, Golubyatnikov and Khlebodarova (2020), doi:10.1186/s12859-020-03598-z. -/
theorem fifth_power_parameters :
    let q := ((2 : ℝ) / 3) ^ ((1 : ℝ) / 5)
    0 < q ∧ q ^ 5 = 2 / 3 ∧ q * (1 + q ^ 5) = 5 * q / 3 ∧ 5 * q ^ 5 / (1 + q ^ 5) = 2 ∧
      √((5 * q ^ 5 / (1 + q ^ 5)) ^ 2 - 1) = √3 := by
  intro q
  have hq : q ^ 5 = 2 / 3 := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ) / 3)]
    norm_num
  refine ⟨by dsimp [q]; positivity, hq, ?_⟩
  rw [hq]
  norm_num
  ring

/-- Let `q = (2/3)^(1/5)`. At Hill exponent five and production rate `5q/3`, for every
real delay `τ`, every positive period `P` of a nonconstant nonnegative solution `x : ℝ → ℝ` of
`x'(t) = (5q/3)/(1+x(t−τ)⁵) − x(t)` satisfies `2π/√3 < P`.

Sources: Eq. (1) of Likhoshvai, Golubyatnikov and Khlebodarova (2020),
doi:10.1186/s12859-020-03598-z. The strict bound is derived here, not stated in that paper. -/
theorem strict_period_bound {τ P : ℝ} {x : ℝ → ℝ} (hP : 0 < P) (hp : Function.Periodic x P)
    (hn : ∀ t, 0 ≤ x t) (hne : ∃ a b, x a ≠ x b)
    (hd : ∀ t, HasDerivAt x
      ((5 * ((2 : ℝ) / 3) ^ ((1 : ℝ) / 5) / 3) / (1 + x (t - τ) ^ 5) - x t) t) :
    2 * π / √3 < P := by
  let q := ((2 : ℝ) / 3) ^ ((1 : ℝ) / 5)
  obtain ⟨hq, hq5, -⟩ := fifth_power_parameters
  change 0 < q at hq
  change q ^ 5 = 2 / 3 at hq5
  apply normalized_bound (τ := τ) (v := fun t => x t / q) hP (fun t => div_nonneg (hn t) hq.le)
    (fun t => congrArg (fun a : ℝ => a / q) (hp t))
  · obtain ⟨a, b, hab⟩ := hne
    exact ⟨a, b, fun h => hab ((div_left_inj₀ hq.ne').mp h)⟩
  · intro t
    convert (hd t).div_const q using 1
    change gain (x (t - τ) / q) - x t / q = (5 * q / 3 / (1 + x (t - τ) ^ 5) - x t) / q
    rw [gain, div_pow, hq5]
    have := hn (t - τ)
    field_simp

end DelayedAutorepressor
