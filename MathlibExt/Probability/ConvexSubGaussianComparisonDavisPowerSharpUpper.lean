/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSharpLower
import MathlibExt.Probability.ConvexSubGaussianComparisonFiniteness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Davis–Power upper bound: `c0 ^ 2` is an admissible variance factor

This file proves `davisPowerSharpUpper`: the square of the Davis–Power constant `c0` is an
admissible variance factor. That is, `c0 ^ 2 > 0`, and every measurable and integrable real random
variable `X` on a probability space with mean `0` and `P(|X| > t) ≤ 2 exp (-t ^ 2 / 2)` for all
`t ≥ 0` is dominated in the convex order by `|c0| G`, where `G` is a standard Gaussian.

## Proof outline

Write `φ` for the standard Gaussian density, `Q` for its upper tail, `B` for half the integral of
the capped envelope `min(1, 2 exp (-s ^ 2 / 2))` over `[0, ∞)`,
`h(x) = 2 x exp (-x ^ 2 / 2) + 2 ∫_x^∞ exp (-s ^ 2 / 2) ds`, and `(a, p0, z, c0)` for the unique
valid solution of the Davis–Power system, so that `h(a) = B`, `p0 = 2 exp (-a ^ 2 / 2)`,
`Q z = p0` and `c0 = B / φ z`.

* *Convex order from hinge comparisons.* By `convexDominated_of_hinge`, it suffices to show
  `E (X - t)₊ ≤ E (c0 G - t)₊` and `E (-X - t)₊ ≤ E (-c0 G - t)₊` for every `t ≥ 0`. Since `-X`
  satisfies the same hypotheses as `X` and `G` is symmetric, the first inequality suffices.
* *The sub-Gaussian side.* By the layer-cake formula, `E (|X| - t)₊` is at most the integral of
  the capped envelope over `(t, ∞)`. For `t = 0` and mean zero this gives `E X₊ ≤ B`. For `t ≥ a`
  it gives `E (X - t)₊ ≤ ∫_t^∞ 2 exp (-s ^ 2 / 2) ds`, which equals `B - a p0` at `t = a` because
  `h(a) = B`. For `0 ≤ t ≤ a`, the pointwise bounds `(x - t)₊ ≤ x₊ - t 1{x > t}` and
  `(x - t)₊ ≤ (x - a)₊ + (a - t) 1{x > t}` give `E (X - t)₊ ≤ B - t p0`, the first when
  `P(X > t) ≥ p0` and the second otherwise.
* *The Gaussian side.* Since `(c0 g - t)₊ ≥ (c0 g - t) 1{g > z}` and `c0 φ z = B`, the stop-loss
  transform `ψ(t) = E (c0 G - t)₊` satisfies `ψ(t) ≥ B - t p0` for every `t`. By the layer-cake
  formula, `ψ(t) = ∫_t^∞ Q(s / c0) ds`. The Mills-ratio bound `u φ(u) ≤ (1 + u ^ 2) Q(u)` for
  `u > 0`, together with `c0 ≥ 2` and `a ^ 2 > 2 log 2 > 4 / 3`, shows that
  `s ↦ Q(s / c0) exp (s ^ 2 / 2)` is monotone on `[a, ∞)`. So `Q(s / c0) - 2 exp (-s ^ 2 / 2)`
  changes sign at most once on `[a, ∞)`, from negative to positive. Hence
  `ψ(t) ≥ ∫_t^∞ 2 exp (-s ^ 2 / 2) ds` for `t ≥ a`: directly if
  `Q(t / c0) ≥ 2 exp (-t ^ 2 / 2)`, and otherwise from `ψ(a) ≥ B - a p0` by comparing the
  integrals over `(a, t]`.
* *The bound `c0 ≥ 2`.* From `min(1, 2y) ≥ 2y - y ^ 2` with `y = exp (-s ^ 2 / 2)` and the
  Gaussian integrals, `2 B ≥ √(2π) - √π / 2 > 8 / 5`. Since `φ z ≤ 1 / √(2π) < 2 / 5`,
  `c0 = B / φ z ≥ 2`.

## Implementation notes

Some elementary facts used here are proved only privately, or inside other proofs, in the other
`ConvexSubGaussianComparison` modules, so private versions are proved here: the integrability of
`G`, the derivative of `x ↦ ∫_x^∞ f`, the continuity of `φ`, the integrability of
`exp (-s ^ 2 / 2)` and of the capped envelope, the identity `∫_w^∞ g φ(g) dg = φ(w)` and the
symmetry of the Gaussian hinge expectations. So is the identity `davisPowerC0 = q.c0` for the
unique valid solution `q`, whose existing proof is in a `WantedExt` module, which no proved library
may import.

## References

* [D. Davis and S. Power, *The sharp one-dimensional convex sub-Gaussian comparison constant*
  (Theorem 1 and its proof: Proposition 11 and Lemmas 8, 12, 14 and 15)][davis2026sharp]
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.ConvexSubGaussianComparison
open MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis

namespace MathlibExt.Probability.ConvexSubGaussianComparisonWanted

open Set Filter Topology

/-! ### The standard Gaussian density and its upper tail -/

/-- The standard Gaussian density in closed form. -/
private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

/-- Continuity of the standard Gaussian density. -/
private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]
  fun_prop

/-- Integrability of `t ↦ exp (-t ^ 2 / 2)`. -/
private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2)) := by
  have e : (fun t : ℝ => Real.exp (-t ^ 2 / 2)) = fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2) := by
    ext t
    congr 1
    ring
  rw [e]
  exact integrable_exp_neg_mul_sq (by norm_num)

/-- A standard Gaussian variable is integrable. -/
private lemma integrable_id_gaussianReal_zero_one :
    Integrable (fun g : ℝ => g) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)

/-- Integrability of `g ↦ g φ(g)`. -/
private lemma integrable_mul_gaussianPDFReal :
    Integrable (fun g : ℝ => g * gaussianPDFReal 0 1 g) := by
  convert (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹ using 1
  funext g
  rw [gaussianPDFReal_zero_one_eq, show -g ^ 2 / 2 = -(1 / 2) * g ^ 2 by ring]
  ring

/-- `∫_w^∞ g φ(g) dg = φ(w)`. -/
private lemma integral_Ioi_mul_gaussianPDFReal (w : ℝ) :
    ∫ g in Ioi w, g * gaussianPDFReal 0 1 g = gaussianPDFReal 0 1 w := by
  have hd : ∀ g ∈ Ioi w,
      HasDerivAt (fun x => -gaussianPDFReal 0 1 x) (g * gaussianPDFReal 0 1 g) g := by
    intro g _
    have h := (((hasDerivAt_id g).pow 2).neg.div_const 2).exp.const_mul
      (-(Real.sqrt (2 * Real.pi))⁻¹)
    convert h using 1
    · funext x
      simp [gaussianPDFReal]
    · simp [gaussianPDFReal]
      ring
  have hl : Tendsto (fun x => -gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot :=
      Tendsto.atBot_div_const two_pos
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
    have h := (Real.tendsto_exp_atBot.comp he).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
    simpa [gaussianPDFReal] using h
  have hcont : Continuous fun x => -gaussianPDFReal 0 1 x :=
    continuous_gaussianPDFReal_zero_one.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hd
    integrable_mul_gaussianPDFReal.integrableOn hl]
  ring

/-- The Gaussian upper tail is nonnegative. -/
private lemma standardNormalTail_nonneg (x : ℝ) : 0 ≤ standardNormalTail x :=
  setIntegral_nonneg measurableSet_Ici fun t _ => gaussianPDFReal_nonneg 0 1 t

/-- The Gaussian upper tail as an integral of `exp (-s ^ 2 / 2)`. -/
private lemma standardNormalTail_eq_integral (x : ℝ) :
    standardNormalTail x =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ s in Ioi x, Real.exp (-s ^ 2 / 2) := by
  rw [standardNormalTail, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ => gaussianPDFReal_zero_one_eq s

/-- The mass of `(u, ∞)` under the standard Gaussian law is `Q(u)`. -/
private lemma gaussianReal_real_Ioi (u : ℝ) :
    (gaussianReal 0 1).real (Ioi u) = standardNormalTail u := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioi fun x _ => gaussianPDFReal_nonneg 0 1 x),
    standardNormalTail, integral_Ici_eq_integral_Ioi]

/-- For a continuous integrable `f`, the derivative of `x ↦ ∫_x^∞ f` is `-f`. -/
private lemma hasDerivAt_integral_Ici {f : ℝ → ℝ} (hf : Continuous f) (hint : Integrable f)
    (x0 : ℝ) : HasDerivAt (fun x => ∫ t in Ici x, f t) (-f x0) x0 := by
  have hsub : ∀ x : ℝ, (∫ t in Ioi x, f t) = (∫ t in Ioi x0, f t) - ∫ t in x0..x, f t := by
    intro x
    have h : (∫ t in Ioi x0, f t) - ∫ t in Ioi x, f t = ∫ t in x0..x, f t :=
      intervalIntegral.integral_Ioi_sub_Ioi' hint.integrableOn hint.integrableOn
    linarith
  have hFTC : HasDerivAt (fun u => ∫ t in x0..u, f t) (f x0) x0 :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_univ (fun x _ => hf.continuousAt) x0
        (mem_univ x0))
      hf.continuousAt
  have hmain : HasDerivAt (fun x => (∫ t in Ioi x0, f t) - ∫ t in x0..x, f t) (-f x0) x0 := by
    simpa using hFTC.const_sub (∫ t in Ioi x0, f t)
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards with x
  rw [integral_Ici_eq_integral_Ioi, hsub x]

/-- The derivative of the Gaussian tail: `Q' = -φ`. -/
private lemma hasDerivAt_standardNormalTail (x : ℝ) :
    HasDerivAt standardNormalTail (-gaussianPDFReal 0 1 x) x :=
  hasDerivAt_integral_Ici continuous_gaussianPDFReal_zero_one (integrable_gaussianPDFReal 0 1) x

/-- Continuity of the Gaussian tail. -/
private lemma continuous_standardNormalTail : Continuous standardNormalTail :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_standardNormalTail x).continuousAt

/-- The upper bound `u Q(u) ≤ φ(u)`. -/
private lemma mul_standardNormalTail_le (u : ℝ) :
    u * standardNormalTail u ≤ gaussianPDFReal 0 1 u := by
  rw [standardNormalTail, integral_Ici_eq_integral_Ioi, ← integral_const_mul,
    ← integral_Ioi_mul_gaussianPDFReal u]
  refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).const_mul u).integrableOn
    integrable_mul_gaussianPDFReal.integrableOn measurableSet_Ioi fun v hv => ?_
  exact mul_le_mul_of_nonneg_right (mem_Ioi.1 hv).le (gaussianPDFReal_nonneg 0 1 v)

/-- The map `s ↦ Q(s / c)` is integrable on `(a, ∞)` for `a, c > 0`. -/
private lemma integrableOn_standardNormalTail_div {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun s => standardNormalTail (s / c)) (Ioi a) := by
  refine Integrable.mono'
    (((integrable_gaussianPDFReal 0 1).comp_div hc.ne').const_mul (c / a)).integrableOn
    (continuous_standardNormalTail.comp (continuous_id.div_const c)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs : a < s := hs
  have h0 := standardNormalTail_nonneg (s / c)
  have h2 : a / c * standardNormalTail (s / c) ≤ gaussianPDFReal 0 1 (s / c) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs.le hc.le) h0).trans
      (mul_standardNormalTail_le (s / c))
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  calc standardNormalTail (s / c) = c / a * (a / c * standardNormalTail (s / c)) := by
        field_simp
    _ ≤ c / a * gaussianPDFReal 0 1 (s / c) := by gcongr

/-- **Mills-ratio lower bound.** For `x > 0`,
`x exp (-x ^ 2 / 2) ≤ (1 + x ^ 2) ∫_x^∞ exp (-s ^ 2 / 2) ds`. -/
private lemma mul_exp_le_mul_integral_Ioi {x : ℝ} (hx : 0 < x) :
    x * Real.exp (-x ^ 2 / 2) ≤ (1 + x ^ 2) * ∫ s in Ioi x, Real.exp (-s ^ 2 / 2) := by
  have hint1 : IntegrableOn (fun s : ℝ => Real.exp (-s ^ 2 / 2)) (Ioi x) :=
    integrable_exp_neg_sq_div_two.integrableOn
  have hint2 : IntegrableOn (fun s : ℝ => Real.exp (-s ^ 2 / 2) / s ^ 2) (Ioi x) := by
    refine Integrable.mono' (hint1.const_mul (x ^ 2)⁻¹)
      (by fun_prop : Measurable fun s : ℝ => Real.exp (-s ^ 2 / 2) / s ^ 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
    have hs : x < s := hs
    have hsq : x ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hx.le hs.le 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hsq) (Real.exp_pos _).le
  have hderiv : ∀ s ∈ Ioi x, HasDerivAt (fun s : ℝ => -Real.exp (-s ^ 2 / 2) / s)
      (Real.exp (-s ^ 2 / 2) + Real.exp (-s ^ 2 / 2) / s ^ 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := (hx.trans hs).ne'
    have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-s) s := by
      convert ((hasDerivAt_pow 2 s).neg.div_const 2) using 1
      ring
    convert h1.exp.fun_neg.fun_div (hasDerivAt_id' s) hs0 using 1
    field_simp
    ring
  have hlim : Tendsto (fun s : ℝ => -Real.exp (-s ^ 2 / 2) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -s ^ 2 / 2) atTop atBot :=
      Tendsto.atBot_div_const two_pos
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
    exact (Real.tendsto_exp_atBot.comp h1).neg.div_atTop tendsto_id
  have hcont : ContinuousWithinAt (fun s : ℝ => -Real.exp (-s ^ 2 / 2) / s) (Ici x) x :=
    (ContinuousAt.div (by fun_prop) continuousAt_id hx.ne').continuousWithinAt
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint1.add hint2) hlim
  rw [integral_add hint1 hint2] at hftc
  have hle : ∫ s in Ioi x, Real.exp (-s ^ 2 / 2) / s ^ 2 ≤
      (x ^ 2)⁻¹ * ∫ s in Ioi x, Real.exp (-s ^ 2 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint2 (hint1.const_mul _) measurableSet_Ioi fun s hs => ?_
    have hs : x < s := hs
    have hsq : x ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hx.le hs.le 2
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hsq) (Real.exp_pos _).le
  have hx2 : 0 < x ^ 2 := by positivity
  set I := ∫ s in Ioi x, Real.exp (-s ^ 2 / 2)
  have key : Real.exp (-x ^ 2 / 2) / x ≤ (1 + (x ^ 2)⁻¹) * I := by
    have : Real.exp (-x ^ 2 / 2) / x = I + ∫ s in Ioi x, Real.exp (-s ^ 2 / 2) / s ^ 2 := by
      rw [hftc]
      ring
    rw [this]
    linarith
  calc x * Real.exp (-x ^ 2 / 2) = x ^ 2 * (Real.exp (-x ^ 2 / 2) / x) := by
        field_simp
    _ ≤ x ^ 2 * ((1 + (x ^ 2)⁻¹) * I) := by gcongr
    _ = (1 + x ^ 2) * I := by
        field_simp
        ring

/-- **Mills-ratio lower bound for the Gaussian tail.** `u φ(u) ≤ (1 + u ^ 2) Q(u)` for
`u > 0`. -/
private lemma mul_gaussianPDFReal_le {u : ℝ} (hu : 0 < u) :
    u * gaussianPDFReal 0 1 u ≤ (1 + u ^ 2) * standardNormalTail u := by
  rw [standardNormalTail_eq_integral, gaussianPDFReal_zero_one_eq]
  have h := mul_exp_le_mul_integral_Ioi hu
  calc u * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (u * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
        ((1 + u ^ 2) * ∫ s in Ioi u, Real.exp (-s ^ 2 / 2)) := by gcongr
    _ = (1 + u ^ 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ s in Ioi u, Real.exp (-s ^ 2 / 2)) := by ring

/-! ### Gaussian stop-loss transforms -/

/-- `E [(c G - t) 1{G > w}] = c φ(w) - t Q(w)` for a standard Gaussian `G`. -/
private lemma integral_indicator_Ioi_gaussianReal (c t w : ℝ) :
    ∫ g, (Ioi w).indicator (fun g => c * g - t) g ∂gaussianReal 0 1 =
      c * gaussianPDFReal 0 1 w - t * standardNormalTail w := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hs : (fun g => gaussianPDFReal 0 1 g • (Ioi w).indicator (fun g => c * g - t) g) =
      (Ioi w).indicator
        (fun g => c * (g * gaussianPDFReal 0 1 g) - t * gaussianPDFReal 0 1 g) := by
    funext g
    by_cases hg : g ∈ Ioi w
    · rw [indicator_of_mem hg, indicator_of_mem hg, smul_eq_mul]
      ring
    · rw [indicator_of_notMem hg, indicator_of_notMem hg, smul_zero]
  rw [hs, integral_indicator measurableSet_Ioi,
    integral_sub (integrable_mul_gaussianPDFReal.const_mul c).integrableOn
      ((integrable_gaussianPDFReal 0 1).const_mul t).integrableOn,
    integral_const_mul, integral_const_mul, integral_Ioi_mul_gaussianPDFReal,
    standardNormalTail, integral_Ici_eq_integral_Ioi]

/-- The lower bound `E (c G - t)₊ ≥ c φ(w) - t Q(w)`, for every `w`. -/
private lemma le_integral_gaussian_hinge (c t w : ℝ) :
    c * gaussianPDFReal 0 1 w - t * standardNormalTail w ≤
      ∫ g, max (c * g - t) 0 ∂gaussianReal 0 1 := by
  have hi : Integrable (fun g : ℝ => c * g - t) (gaussianReal 0 1) :=
    (integrable_id_gaussianReal_zero_one.const_mul c).sub (integrable_const t)
  rw [← integral_indicator_Ioi_gaussianReal]
  refine integral_mono (hi.indicator measurableSet_Ioi) hi.pos_part fun g => ?_
  by_cases hg : g ∈ Ioi w
  · rw [indicator_of_mem hg]
    exact le_max_left _ _
  · rw [indicator_of_notMem hg]
    exact le_max_right _ _

/-- Shifting a set integral over `(0, ∞)`. -/
private lemma setIntegral_Ioi_zero_comp_add (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in Ioi (0 : ℝ), f (t + s) = ∫ s in Ioi t, f s := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) ((Ioi t).indicator f) t]
  congr 1
  funext s
  by_cases hs : 0 < s
  · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs),
      indicator_of_mem (show s + t ∈ Ioi t by simpa using hs), add_comm]
  · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs),
      indicator_of_notMem (show s + t ∉ Ioi t by simpa using hs)]

/-- Layer cake for the Gaussian stop-loss transform: `E (c G - t)₊ = ∫_t^∞ Q(s / c) ds`. -/
private lemma integral_gaussian_hinge_eq {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∫ g, max (c * g - t) 0 ∂gaussianReal 0 1 = ∫ s in Ioi t, standardNormalTail (s / c) := by
  have hi : Integrable (fun g => max (c * g - t) 0) (gaussianReal 0 1) :=
    ((integrable_id_gaussianReal_zero_one.const_mul c).sub (integrable_const t)).pos_part
  rw [hi.integral_eq_integral_meas_lt (Eventually.of_forall fun g => le_max_right _ _),
    ← setIntegral_Ioi_zero_comp_add (fun s => standardNormalTail (s / c)) t]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  have hset : {g : ℝ | s < max (c * g - t) 0} = Ioi ((t + s) / c) := by
    ext g
    simp only [mem_ofPred_eq, mem_Ioi, lt_max_iff, div_lt_iff₀ hc]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h (not_lt.mpr hs.le)
    · intro h
      left
      linarith
  rw [hset, gaussianReal_real_Ioi]

/-- The stop-loss transforms of `c G` and `-c G` agree. -/
private lemma integral_gaussian_hinge_neg (c t : ℝ) :
    ∫ g, max (-(c * g) - t) 0 ∂gaussianReal 0 1 = ∫ g, max (c * g - t) 0 ∂gaussianReal 0 1 := by
  have hmap : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  calc ∫ g, max (-(c * g) - t) 0 ∂gaussianReal 0 1
      = ∫ g, (fun y => max (c * y - t) 0) (-g) ∂gaussianReal 0 1 := by
        simp only [mul_neg]
    _ = ∫ y, max (c * y - t) 0 ∂(gaussianReal 0 1).map (fun x => -x) :=
        (integral_map measurable_neg.aemeasurable
          (by fun_prop : Continuous fun y : ℝ => max (c * y - t) 0).aestronglyMeasurable).symm
    _ = ∫ g, max (c * g - t) 0 ∂gaussianReal 0 1 := by rw [hmap]

/-! ### The Davis–Power solution -/

/-- The Davis–Power constant is the `c0` entry of the unique valid solution. -/
private lemma davisPowerC0_eq_c0 {q : DavisPowerSolution} (hq : q.IsValid)
    (hu : ∀ r : DavisPowerSolution, r.IsValid → r = q) : davisPowerC0 = q.c0 := by
  have h : davisPowerC0Values = {q.c0} := by
    ext c
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact mem_singleton_iff.2 (congrArg DavisPowerSolution.c0 (hu r hr))
    · intro hc
      exact ⟨q, hq, (mem_singleton_iff.1 hc).symm⟩
  rw [davisPowerC0, h, csInf_singleton]

/-- The capped envelope is nonnegative. -/
private lemma gaussianTailEnvelope_nonneg (t : ℝ) : 0 ≤ gaussianTailEnvelope t :=
  le_min zero_le_one (by positivity)

/-- The capped envelope is integrable. -/
private lemma integrable_gaussianTailEnvelope : Integrable gaussianTailEnvelope := by
  refine (integrable_exp_neg_sq_div_two.const_mul 2).mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (continuous_const.min (continuous_const.mul (by fun_prop))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (gaussianTailEnvelope_nonneg t)]
    exact min_le_right _ _

/-- The Davis–Power constant `c0` is at least `2`. -/
private lemma two_le_c0 {q : DavisPowerSolution} (hq : q.IsValid) : 2 ≤ q.c0 := by
  have hi1 : IntegrableOn (fun x : ℝ => 2 * Real.exp (-(1 / 2) * x ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2).integrableOn
  have hi2 : IntegrableOn (fun x : ℝ => Real.exp (-1 * x ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
  have hlow : ∫ x in Ioi (0 : ℝ), (2 * Real.exp (-(1 / 2) * x ^ 2) - Real.exp (-1 * x ^ 2)) ≤
      ∫ x in Ioi (0 : ℝ), gaussianTailEnvelope x := by
    refine setIntegral_mono_on (hi1.sub hi2) integrable_gaussianTailEnvelope.integrableOn
      measurableSet_Ioi fun x _ => ?_
    have hy : Real.exp (-1 * x ^ 2) = Real.exp (-(1 / 2) * x ^ 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have he : Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 2) * x ^ 2) := by
      congr 1
      ring
    rw [hy, gaussianTailEnvelope, he]
    exact le_min (by nlinarith [sq_nonneg (1 - Real.exp (-(1 / 2) * x ^ 2))])
      (by nlinarith [sq_nonneg (Real.exp (-(1 / 2) * x ^ 2))])
  rw [integral_sub hi1 hi2, integral_const_mul, integral_gaussian_Ioi, integral_gaussian_Ioi,
    ← integral_Ici_eq_integral_Ioi, ← davisPowerA] at hlow
  have hs1 : (2.5 : ℝ) ≤ Real.sqrt (Real.pi / (1 / 2)) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [Real.pi_gt_d2])
  have hs2 : Real.sqrt (Real.pi / 1) ≤ 1.78 :=
    (Real.sqrt_le_left (by norm_num)).2 (by nlinarith [Real.pi_lt_d2])
  have hB : (2.5 - 1.78 / 2) / 2 ≤ davisPowerB := by
    rw [davisPowerB]
    linarith
  have hφpos : 0 < gaussianPDFReal 0 1 q.z := gaussianPDFReal_pos 0 1 q.z one_ne_zero
  have hφ : gaussianPDFReal 0 1 q.z ≤ 1 / 2.5 := by
    rw [gaussianPDFReal_zero_one_eq]
    have h1 : Real.exp (-q.z ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q.z])
    have h2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2.5 := by
      rw [inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) (hs1.trans_eq ?_)
      congr 1
      ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-q.z ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := by gcongr
      _ ≤ 1 / 2.5 := by linarith
  rw [hq.2.2.2.2.2.2, le_div_iff₀ hφpos]
  linarith

/-- The threshold `a` is positive. -/
private lemma a_pos {q : DavisPowerSolution} (hq : q.IsValid) : 0 < q.a :=
  (Real.sqrt_nonneg _).trans_lt hq.1

/-- The threshold `a` satisfies `a ^ 2 ≥ 4 / 3`, since `a ^ 2 > 2 log 2`. -/
private lemma four_div_three_le_a_sq {q : DavisPowerSolution} (hq : q.IsValid) :
    4 / 3 ≤ q.a ^ 2 := by
  have h1 : 2 * Real.log 2 < q.a ^ 2 := (Real.sqrt_lt' (a_pos hq)).1 hq.1
  linarith [Real.log_two_gt_d9]

/-- For `s ≥ a`, the capped envelope is `2 exp (-s ^ 2 / 2)`. -/
private lemma gaussianTailEnvelope_eq_of_le {q : DavisPowerSolution} (hq : q.IsValid) {s : ℝ}
    (hs : q.a ≤ s) : gaussianTailEnvelope s = 2 * Real.exp (-s ^ 2 / 2) := by
  have ha : 0 ≤ q.a := (a_pos hq).le
  have hb : 2 * Real.exp (-s ^ 2 / 2) ≤ q.p0 := by
    rw [hq.2.2.1]
    gcongr
  exact min_eq_right (hb.trans hq.2.2.2.2.1.le)

/-- `∫_a^∞ 2 exp (-s ^ 2 / 2) ds = B - a p0`. -/
private lemma integral_Ioi_a_two_mul_exp {q : DavisPowerSolution} (hq : q.IsValid) :
    ∫ s in Ioi q.a, 2 * Real.exp (-s ^ 2 / 2) = davisPowerB - q.a * q.p0 := by
  have hb := hq.2.1
  unfold davisPowerH at hb
  rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi, hq.2.2.1]
  linear_combination hb

/-- The tangent line: `E (c0 G - u)₊ ≥ B - u p0` for every `u`. -/
private lemma line_le_integral_gaussian_hinge {q : DavisPowerSolution} (hq : q.IsValid) (u : ℝ) :
    davisPowerB - u * q.p0 ≤ ∫ g, max (q.c0 * g - u) 0 ∂gaussianReal 0 1 := by
  have hφz : 0 < gaussianPDFReal 0 1 q.z := gaussianPDFReal_pos 0 1 q.z one_ne_zero
  have hcφ : q.c0 * gaussianPDFReal 0 1 q.z = davisPowerB := by
    rw [hq.2.2.2.2.2.2, div_mul_cancel₀ _ hφz.ne']
  have h := le_integral_gaussian_hinge q.c0 u q.z
  rwa [hcφ, hq.2.2.2.2.2.1] at h

/-! ### The monotone ratio -/

/-- The ratio `s ↦ Q(s / c) exp (s ^ 2 / 2)` is monotone on `[a, ∞)` when `c ≥ 2`, `a > 0` and
`a ^ 2 ≥ 4 / 3`. -/
private lemma monotoneOn_tail_ratio {a c : ℝ} (ha : 0 < a) (ha2 : 4 / 3 ≤ a ^ 2) (hc : 2 ≤ c) :
    MonotoneOn (fun s => standardNormalTail (s / c) * Real.exp (s ^ 2 / 2)) (Ici a) := by
  have hc0 : 0 < c := by linarith
  have hd : ∀ s : ℝ, HasDerivAt (fun s => standardNormalTail (s / c) * Real.exp (s ^ 2 / 2))
      (-gaussianPDFReal 0 1 (s / c) * (1 / c) * Real.exp (s ^ 2 / 2) +
        standardNormalTail (s / c) * (Real.exp (s ^ 2 / 2) * s)) s := by
    intro s
    have h1 : HasDerivAt (fun s => standardNormalTail (s / c))
        (-gaussianPDFReal 0 1 (s / c) * (1 / c)) s :=
      HasDerivAt.comp (h₂ := standardNormalTail) s (hasDerivAt_standardNormalTail (s / c))
        ((hasDerivAt_id' s).div_const c)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2)) (Real.exp (s ^ 2 / 2) * s) s := by
      convert ((hasDerivAt_pow 2 s).div_const 2).exp using 1
      ring
    exact h1.fun_mul h2
  refine monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [interior_Ici] at hs
  have hs : a < s := hs
  rw [(hd s).deriv]
  have hu : 0 < s / c := div_pos (ha.trans hs) hc0
  have hM := mul_gaussianPDFReal_le hu
  have hQ := standardNormalTail_nonneg (s / c)
  have he := Real.exp_pos (s ^ 2 / 2)
  have hs2 : 4 / 3 ≤ c ^ 2 * (s / c) ^ 2 := by
    have : c ^ 2 * (s / c) ^ 2 = s ^ 2 := by
      field_simp
    rw [this]
    exact ha2.trans (pow_le_pow_left₀ ha.le hs.le 2)
  have hc2 : 4 ≤ c ^ 2 := by nlinarith
  have hk : 1 + (s / c) ^ 2 ≤ c ^ 2 * (s / c) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc2) (sq_nonneg (s / c))]
  have key : gaussianPDFReal 0 1 (s / c) ≤ c ^ 2 * (s / c) * standardNormalTail (s / c) := by
    refine le_of_mul_le_mul_left ?_ hu
    calc s / c * gaussianPDFReal 0 1 (s / c) ≤ (1 + (s / c) ^ 2) * standardNormalTail (s / c) :=
          hM
      _ ≤ c ^ 2 * (s / c) ^ 2 * standardNormalTail (s / c) :=
          mul_le_mul_of_nonneg_right hk hQ
      _ = s / c * (c ^ 2 * (s / c) * standardNormalTail (s / c)) := by ring
  have hrw : -gaussianPDFReal 0 1 (s / c) * (1 / c) * Real.exp (s ^ 2 / 2) +
      standardNormalTail (s / c) * (Real.exp (s ^ 2 / 2) * s) =
      Real.exp (s ^ 2 / 2) / c *
        (c ^ 2 * (s / c) * standardNormalTail (s / c) - gaussianPDFReal 0 1 (s / c)) := by
    field_simp
    ring
  rw [hrw]
  exact mul_nonneg (div_nonneg he.le hc0.le) (by linarith)

/-- **Gaussian side above `a`.** For `t ≥ a`,
`∫_t^∞ 2 exp (-s ^ 2 / 2) ds ≤ ∫_t^∞ Q(s / c0) ds`. -/
private lemma integral_Ioi_two_mul_exp_le {q : DavisPowerSolution} (hq : q.IsValid) {t : ℝ}
    (ht : q.a ≤ t) :
    ∫ s in Ioi t, 2 * Real.exp (-s ^ 2 / 2) ≤ ∫ s in Ioi t, standardNormalTail (s / q.c0) := by
  have hc2 := two_le_c0 hq
  have hc : 0 < q.c0 := by linarith
  have ha := a_pos hq
  have hR := monotoneOn_tail_ratio ha (four_div_three_le_a_sq hq) hc2
  have hQi : IntegrableOn (fun s => standardNormalTail (s / q.c0)) (Ioi q.a) :=
    integrableOn_standardNormalTail_div ha hc
  have hEi : IntegrableOn (fun s : ℝ => 2 * Real.exp (-s ^ 2 / 2)) (Ioi q.a) :=
    (integrable_exp_neg_sq_div_two.const_mul 2).integrableOn
  have hiff : ∀ s : ℝ, 2 * Real.exp (-s ^ 2 / 2) ≤ standardNormalTail (s / q.c0) ↔
      2 ≤ standardNormalTail (s / q.c0) * Real.exp (s ^ 2 / 2) := by
    intro s
    rw [show -s ^ 2 / 2 = -(s ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
  have hsub : Ioi t ⊆ Ioi q.a := Ioi_subset_Ioi ht
  by_cases hRt : 2 ≤ standardNormalTail (t / q.c0) * Real.exp (t ^ 2 / 2)
  · refine setIntegral_mono_on (hEi.mono_set hsub) (hQi.mono_set hsub) measurableSet_Ioi
      fun s hs => (hiff s).2 (hRt.trans ?_)
    exact hR (mem_Ici.2 ht) (mem_Ici.2 (ht.trans (mem_Ioi.1 hs).le)) (mem_Ioi.1 hs).le
  · have hRt : standardNormalTail (t / q.c0) * Real.exp (t ^ 2 / 2) < 2 := not_le.1 hRt
    have hlow : ∫ s in Ioi q.a, 2 * Real.exp (-s ^ 2 / 2) ≤
        ∫ s in Ioi q.a, standardNormalTail (s / q.c0) := by
      rw [integral_Ioi_a_two_mul_exp hq, ← integral_gaussian_hinge_eq hc]
      exact line_le_integral_gaussian_hinge hq q.a
    have hmid : ∫ s in Ioc q.a t, standardNormalTail (s / q.c0) ≤
        ∫ s in Ioc q.a t, 2 * Real.exp (-s ^ 2 / 2) := by
      refine setIntegral_mono_on (hQi.mono_set Ioc_subset_Ioi_self)
        (hEi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs => ?_
      by_contra hcon
      have h1 := (hiff s).1 (not_le.1 hcon).le
      have h2 : standardNormalTail (s / q.c0) * Real.exp (s ^ 2 / 2) ≤
          standardNormalTail (t / q.c0) * Real.exp (t ^ 2 / 2) :=
        hR (mem_Ici.2 hs.1.le) (mem_Ici.2 ht) hs.2
      linarith
    have hsplitQ := setIntegral_union (f := fun s => standardNormalTail (s / q.c0))
      Ioc_disjoint_Ioi_same measurableSet_Ioi (hQi.mono_set Ioc_subset_Ioi_self)
      (hQi.mono_set hsub)
    have hsplitE := setIntegral_union (f := fun s : ℝ => 2 * Real.exp (-s ^ 2 / 2))
      Ioc_disjoint_Ioi_same measurableSet_Ioi (hEi.mono_set Ioc_subset_Ioi_self)
      (hEi.mono_set hsub)
    rw [Ioc_union_Ioi_eq_Ioi ht] at hsplitQ hsplitE
    linarith

/-! ### The sub-Gaussian side -/

/-- If `X` has a 1-sub-Gaussian tail, then so does `-X`. -/
private lemma isOneSubGaussianTail_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : IsOneSubGaussianTail μ X) :
    IsOneSubGaussianTail μ (fun ω => -X ω) where
  measurable := hX.measurable.neg
  integrable := hX.integrable.neg
  mean_zero := by rw [integral_neg, hX.mean_zero, neg_zero]
  tail_le t ht := by simpa only [abs_neg] using hX.tail_le t ht

/-- Layer cake: `E (|X| - t)₊ ≤ ∫_t^∞ min(1, 2 exp (-s ^ 2 / 2)) ds` for `t ≥ 0`. -/
private lemma integral_max_abs_sub_le_envelope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : IsOneSubGaussianTail μ X) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, max (|X ω| - t) 0 ∂μ ≤ ∫ s in Ioi t, gaussianTailEnvelope s := by
  have hint : Integrable (fun ω => max (|X ω| - t) 0) μ :=
    (hX.integrable.abs.sub (integrable_const t)).pos_part
  rw [hint.integral_eq_integral_meas_lt (Eventually.of_forall fun ω => le_max_right _ _),
    ← setIntegral_Ioi_zero_comp_add gaussianTailEnvelope t]
  refine integral_mono_of_nonneg (Eventually.of_forall fun s => measureReal_nonneg)
    (integrable_gaussianTailEnvelope.comp_add_left t).integrableOn ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs : 0 < s := hs
  have hset : {ω | s < max (|X ω| - t) 0} = {ω | |X ω| > t + s} := by
    ext ω
    simp only [mem_ofPred_eq, lt_max_iff, gt_iff_lt]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h (not_lt.mpr hs.le)
    · intro h
      left
      linarith
  change μ.real {ω | s < max (|X ω| - t) 0} ≤ gaussianTailEnvelope (t + s)
  rw [hset, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (gaussianTailEnvelope_nonneg _)
    (hX.tail_le_envelope (by linarith))

/-- `E X₊ ≤ B` for a variable with mean zero and a 1-sub-Gaussian tail. -/
private lemma integral_max_zero_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : IsOneSubGaussianTail μ X) :
    ∫ ω, max (X ω) 0 ∂μ ≤ davisPowerB := by
  have h1 := integral_max_abs_sub_le_envelope hX le_rfl
  have h2 : (fun ω => max (|X ω| - 0) 0) = fun ω => 2 * max (X ω) 0 - X ω := by
    funext ω
    rcases le_total 0 (X ω) with h | h
    · rw [abs_of_nonneg h, sub_zero, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, sub_zero, max_eq_left (neg_nonneg.2 h), max_eq_right h]
      ring
  rw [h2, integral_sub (hX.integrable.pos_part.const_mul 2) hX.integrable, integral_const_mul,
    hX.mean_zero, ← integral_Ici_eq_integral_Ioi, ← davisPowerA] at h1
  rw [davisPowerB]
  linarith

/-- For `t ≥ a`, `E (X - t)₊ ≤ ∫_t^∞ 2 exp (-s ^ 2 / 2) ds`. -/
private lemma integral_hinge_le_tail {q : DavisPowerSolution} (hq : q.IsValid) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : IsOneSubGaussianTail μ X) {t : ℝ} (ht : q.a ≤ t) :
    ∫ ω, max (X ω - t) 0 ∂μ ≤ ∫ s in Ioi t, 2 * Real.exp (-s ^ 2 / 2) := by
  have ha : 0 ≤ q.a := (a_pos hq).le
  calc ∫ ω, max (X ω - t) 0 ∂μ ≤ ∫ ω, max (|X ω| - t) 0 ∂μ :=
        integral_mono (hX.integrable.sub (integrable_const t)).pos_part
          (hX.integrable.abs.sub (integrable_const t)).pos_part
          fun ω => max_le_max (by linarith [le_abs_self (X ω)]) le_rfl
    _ ≤ ∫ s in Ioi t, gaussianTailEnvelope s := integral_max_abs_sub_le_envelope hX (ha.trans ht)
    _ = ∫ s in Ioi t, 2 * Real.exp (-s ^ 2 / 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun s hs =>
          gaussianTailEnvelope_eq_of_le hq (ht.trans (mem_Ioi.1 hs).le)

/-- For `0 ≤ t ≤ a`, `E (X - t)₊ ≤ B - t p0`. -/
private lemma integral_hinge_le_line {q : DavisPowerSolution} (hq : q.IsValid) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : IsOneSubGaussianTail μ X) {t : ℝ} (ht0 : 0 ≤ t) (hta : t ≤ q.a) :
    ∫ ω, max (X ω - t) 0 ∂μ ≤ davisPowerB - t * q.p0 := by
  set S : Set Ω := {ω | t < X ω}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hX.measurable
  have hind : Integrable (S.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hSm
  have hindint : ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real S := by
    rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one]
  have hint : Integrable (fun ω => max (X ω - t) 0) μ :=
    (hX.integrable.sub (integrable_const t)).pos_part
  have hia : Integrable (fun ω => max (X ω - q.a) 0) μ :=
    (hX.integrable.sub (integrable_const q.a)).pos_part
  rcases le_or_gt q.p0 (μ.real S) with hm | hm
  · have hle : ∫ ω, max (X ω - t) 0 ∂μ ≤
        ∫ ω, (max (X ω) 0 - t * S.indicator (fun _ => (1 : ℝ)) ω) ∂μ := by
      refine integral_mono hint (hX.integrable.pos_part.sub (hind.const_mul t)) fun ω => ?_
      by_cases hω : ω ∈ S
      · have hω' : t < X ω := hω
        simp only [indicator_of_mem hω, mul_one]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      · have hω' : X ω ≤ t := not_lt.1 hω
        simp only [indicator_of_notMem hω, mul_zero, sub_zero]
        rw [max_eq_right (by linarith)]
        exact le_max_right _ _
    rw [integral_sub hX.integrable.pos_part (hind.const_mul t), integral_const_mul,
      hindint] at hle
    have hpos := integral_max_zero_le hX
    nlinarith
  · have hle : ∫ ω, max (X ω - t) 0 ∂μ ≤
        ∫ ω, (max (X ω - q.a) 0 + (q.a - t) * S.indicator (fun _ => (1 : ℝ)) ω) ∂μ := by
      refine integral_mono hint (hia.add (hind.const_mul (q.a - t))) fun ω => ?_
      by_cases hω : ω ∈ S
      · have hω' : t < X ω := hω
        simp only [indicator_of_mem hω, mul_one]
        rw [max_eq_left (by linarith : 0 ≤ X ω - t)]
        linarith [le_max_left (X ω - q.a) 0]
      · have hω' : X ω ≤ t := not_lt.1 hω
        simp only [indicator_of_notMem hω, mul_zero, add_zero]
        rw [max_eq_right (by linarith : X ω - t ≤ 0)]
        exact le_max_right _ _
    rw [integral_add hia (hind.const_mul (q.a - t)), integral_const_mul, hindint] at hle
    have htail := integral_hinge_le_tail hq hX le_rfl
    rw [integral_Ioi_a_two_mul_exp hq] at htail
    nlinarith

/-- **Hinge comparison.** For `t ≥ 0`, `E (X - t)₊ ≤ E (c0 G - t)₊`. -/
private lemma integral_hinge_le_gaussian {q : DavisPowerSolution} (hq : q.IsValid) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : IsOneSubGaussianTail μ X) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, max (X ω - t) 0 ∂μ ≤ ∫ g, max (q.c0 * g - t) 0 ∂gaussianReal 0 1 := by
  rcases le_total t q.a with hta | hat
  · exact (integral_hinge_le_line hq hX ht hta).trans (line_le_integral_gaussian_hinge hq t)
  · refine (integral_hinge_le_tail hq hX hat).trans ?_
    rw [integral_gaussian_hinge_eq (by linarith [two_le_c0 hq])]
    exact integral_Ioi_two_mul_exp_le hq hat

/-- **Davis–Power upper bound: $c_0^2$ is an admissible variance factor.** Let $c_0$ be the
Davis–Power constant and $G$ a standard Gaussian. Then $c_0^2 > 0$, and every real random
variable $X$ on a probability space that is measurable and integrable, has mean $0$ and satisfies
$\mathbb{P}(|X| > t) \le 2e^{-t^2/2}$ for all $t \ge 0$ is dominated by $|c_0|\,G$ in the convex
order. Here a real random variable $X$ is dominated by $Y$ in the convex order when
$\mathbb{E} f(X) \le \mathbb{E} f(Y)$ for every convex $f : \mathbb{R} \to \mathbb{R}$ such that
$f(X)$ and $f(Y)$ are integrable.

Source: Davis–Power (2026), Theorem 1, the exact `c0^2` comparator upper bound. -/
theorem davisPowerSharpUpper :
    IsAdmissibleConstant (ENNReal.ofReal (davisPowerC0 ^ 2)) := by
  obtain ⟨q, hq, hu⟩ := davisPowerSystem_existsUnique
  have hc : 0 < q.c0 := by linarith [two_le_c0 hq]
  rw [davisPowerC0_eq_c0 hq hu]
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_pos.2 (by positivity), fun Ω _ μ _ X hX => ?_⟩
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq hc.le]
  refine convexDominated_of_hinge hX.integrable
    (integrable_id_gaussianReal_zero_one.const_mul q.c0) ?_
    (fun t ht => integral_hinge_le_gaussian hq hX ht) fun t ht => ?_
  · rw [hX.mean_zero, integral_const_mul, integral_id_gaussianReal, mul_zero]
  · rw [integral_gaussian_hinge_neg]
    exact integral_hinge_le_gaussian hq (isOneSubGaussianTail_neg hX) ht

end MathlibExt.Probability.ConvexSubGaussianComparisonWanted
