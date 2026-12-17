/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UnitInterval
public import MathlibExt.Probability.Quantile

/-!
# The quantile regression loss

For a quantile `τ ∈ [0, 1]` let `ρ_τ(u) = u (τ - δ_{u < 0})`. The quantile regression loss of a
probability distribution `Z` on `ℝ` at `θ ∈ ℝ` is the Bochner integral `∫ ρ_τ(z - θ) dZ(z)`; when
`Z` has a finite first moment, it is the expectation `𝔼_{Ẑ ∼ Z}[ρ_τ(Ẑ - θ)]`.

## Main definitions

* `checkFunction τ u`: the function `ρ_τ(u) = u (τ - δ_{u < 0})`.
* `quantileRegressionLoss τ Z θ`: the quantile regression loss `𝓛^τ_QR(θ)`.

## Main statements

* `isMinOn_integral_abs_cdfQuantile_sub`: for a real probability distribution with a finite
  first moment, quantile function `F⁻¹` and `0 ≤ τ < τ' ≤ 1`, `F⁻¹((τ + τ')/2)` minimizes
  `θ ↦ ∫_τ^τ' |F⁻¹(ω) - θ| dω`, uniquely when `F⁻¹` is continuous at `(τ + τ')/2`, and, when `F`
  is continuous, the minimizers are the `θ` with `F(θ) = (τ + τ')/2`.
* `checkFunction_nonneg`, `checkFunction_le_abs`: `0 ≤ ρ_τ(u) ≤ |u|`.
* `integrable_checkFunction`: when `Z` has a finite first moment, `ρ_τ(· - θ)` is
  `Z`-integrable, so the loss is the expectation of a real random variable.

## Conventions

The loss is the Bochner integral, which is `0` when `ρ_τ(· - θ)` is not `Z`-integrable, whereas
`ρ_τ ≥ 0` gives the expectation the value `+∞` then.

## References

* W. Dabney, M. Rowland, M. G. Bellemare and R. Munos, *Distributional Reinforcement Learning With
  Quantile Regression*, AAAI 2018, Lemma 2 and equation (8) (p. 2895).
-/

@[expose] public section

namespace Cslib.MachineLearning.QuantileRegression

open MeasureTheory

-- The function `ρ_τ(u) = u (τ - δ_{u < 0})`, where `δ_{u < 0}` is `1` if `u < 0` and `0`
-- otherwise.
noncomputable def checkFunction (τ : unitInterval) (u : ℝ) : ℝ :=
  u * ((τ : ℝ) - if u < 0 then 1 else 0)

-- `ρ_τ ≥ 0` for `τ ∈ [0, 1]`.
theorem checkFunction_nonneg (τ : unitInterval) (u : ℝ) : 0 ≤ checkFunction τ u := by
  have h0 : (0 : ℝ) ≤ τ := τ.2.1
  have h1 : (τ : ℝ) ≤ 1 := τ.2.2
  unfold checkFunction
  split_ifs with hu
  · exact mul_nonneg_of_nonpos_of_nonpos hu.le (by linarith)
  · exact mul_nonneg (not_lt.1 hu) (by linarith)

-- `ρ_τ(u) ≤ |u|` for `τ ∈ [0, 1]`.
theorem checkFunction_le_abs (τ : unitInterval) (u : ℝ) : checkFunction τ u ≤ |u| := by
  have h0 : (0 : ℝ) ≤ τ := τ.2.1
  have h1 : (τ : ℝ) ≤ 1 := τ.2.2
  unfold checkFunction
  split_ifs with hu
  · rw [abs_of_neg hu]
    nlinarith
  · rw [abs_of_nonneg (not_lt.1 hu)]
    nlinarith [not_lt.1 hu]

-- `ρ_τ` is measurable.
theorem measurable_checkFunction (τ : unitInterval) : Measurable (checkFunction τ) := by
  unfold checkFunction
  exact measurable_id.mul (measurable_const.sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const))

/-- **Quantile regression loss.** For a quantile $\tau \in [0, 1]$ let
$\rho_\tau(u) = u\,(\tau - \delta_{\{u < 0\}})$ for $u \in \mathbb{R}$, where
$\delta_{\{u < 0\}}$ is $1$ if $u < 0$ and $0$ otherwise. For a probability distribution $Z$ on
$\mathbb{R}$ and $\theta \in \mathbb{R}$, the quantile regression loss is the Bochner integral
$\mathcal{L}^\tau_{\mathrm{QR}}(\theta) = \int \rho_\tau(z - \theta)\,dZ(z)$, which is $0$ when
$z \mapsto \rho_\tau(z - \theta)$ is not $Z$-integrable. When $Z$ has finite first moment,
$\mathbb{E}_{\hat Z \sim Z}[\lvert \hat Z \rvert] < \infty$, that function is $Z$-integrable and
$\mathcal{L}^\tau_{\mathrm{QR}}(\theta) = \mathbb{E}_{\hat Z \sim Z}[\rho_\tau(\hat Z - \theta)]$.

The quantile `τ` is a point of `unitInterval`, the function `ρ_τ` is `checkFunction τ`, and `Z`
is a `ProbabilityMeasure ℝ`; the definition takes no hypothesis on `Z`. A finite first moment
suffices for the integrability (`integrable_checkFunction`, whose hypothesis `Integrable id Z` is
that moment). Where `z ↦ ρ_τ(z - θ)` is not `Z`-integrable, the expectation of the nonnegative
`ρ_τ(Ẑ - θ)` is `+∞`, whereas the integral is `0`. The source defines the loss as the
expectation, for a distribution `Z`; with a finite first moment that is the case above.

Source: W. Dabney, M. Rowland, M. G. Bellemare and R. Munos, *Distributional Reinforcement
Learning With Quantile Regression*, AAAI 2018, equation (8) (p. 2895). -/
noncomputable def quantileRegressionLoss (τ : unitInterval) (Z : ProbabilityMeasure ℝ)
    (θ : ℝ) : ℝ :=
  ∫ z, checkFunction τ (z - θ) ∂(Z : Measure ℝ)

-- When `Z` has a finite first moment, `z ↦ ρ_τ(z - θ)` is `Z`-integrable.
theorem integrable_checkFunction (τ : unitInterval) {Z : ProbabilityMeasure ℝ}
    (hZ : Integrable id (Z : Measure ℝ)) (θ : ℝ) :
    Integrable (fun z => checkFunction τ (z - θ)) (Z : Measure ℝ) := by
  refine Integrable.mono' ((hZ.sub (integrable_const θ)).abs) ?_ ?_
  · exact ((measurable_checkFunction τ).comp (measurable_id.sub_const θ)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (checkFunction_nonneg τ _)]
    exact checkFunction_le_abs τ _

-- The loss is nonnegative.
theorem quantileRegressionLoss_nonneg (τ : unitInterval) (Z : ProbabilityMeasure ℝ) (θ : ℝ) :
    0 ≤ quantileRegressionLoss τ Z θ :=
  integral_nonneg fun _ => checkFunction_nonneg τ _

/-! ### Quantile midpoints minimize the 1-Wasserstein error on an interval -/

section Midpoint

open ProbabilityTheory Set intervalIntegral

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

-- With a finite first moment, the quantile function is integrable on `[0, 1]`.
theorem integrableOn_cdfQuantile (hμ : Integrable id μ) :
    IntegrableOn (cdfQuantile μ) (Icc 0 1) := by
  have h := (integrable_map_measure (μ := volume.restrict (Icc (0 : ℝ) 1)) (g := id)
    aestronglyMeasurable_id (measurable_cdfQuantile μ).aemeasurable).1
  rw [map_cdfQuantile_restrict_Icc μ] at h
  exact h hμ

variable {μ}

-- With a finite first moment, `ω ↦ |F⁻¹(ω) - θ|` is integrable on `[0, 1]`.
theorem integrableOn_abs_cdfQuantile_sub (hμ : Integrable id μ) (θ : ℝ) :
    IntegrableOn (fun ω => |cdfQuantile μ ω - θ|) (Icc 0 1) :=
  ((integrableOn_cdfQuantile μ hμ).sub (integrableOn_const (by simp))).abs

-- ... hence interval integrable between any two points of `[0, 1]`.
theorem intervalIntegrable_abs_cdfQuantile_sub (hμ : Integrable id μ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    IntervalIntegrable (fun ω => |cdfQuantile μ ω - θ|) volume a b :=
  ((integrableOn_abs_cdfQuantile_sub hμ θ).mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

private theorem sub_le_of_le {q c : ℝ} (hq : q ≤ c) (θ : ℝ) : θ - c ≤ |q - θ| - |q - c| := by
  rw [abs_of_nonpos (sub_nonpos.2 hq)]
  linarith [neg_le_abs (q - θ)]

private theorem sub_le_of_ge {q c : ℝ} (hq : c ≤ q) (θ : ℝ) : c - θ ≤ |q - θ| - |q - c| := by
  rw [abs_of_nonneg (sub_nonneg.2 hq)]
  linarith [le_abs_self (q - θ)]

-- An integral over `[u, v]` of a function nonnegative on `(u, v)` and positive on a nonempty
-- `(a, b) ⊆ (u, v)` is positive.
private theorem integral_pos_of_nonneg_of_pos_on {f : ℝ → ℝ} {u v a b : ℝ}
    (hf : IntervalIntegrable f volume u v) (hua : u ≤ a) (hab : a < b) (hbv : b ≤ v)
    (h0 : ∀ x ∈ Ioo u v, 0 ≤ f x) (hpos : ∀ x ∈ Ioo a b, 0 < f x) :
    0 < ∫ x in u..v, f x := by
  have huv : u ≤ v := hua.trans (hab.le.trans hbv)
  have hsub : ∀ {c d : ℝ}, u ≤ c → c ≤ d → d ≤ v → IntervalIntegrable f volume c d :=
    fun hc hcd hd => hf.mono_set (by
      rw [uIcc_of_le hcd, uIcc_of_le huv]
      exact Icc_subset_Icc hc hd)
  have hnn : ∀ {c d : ℝ}, u ≤ c → c ≤ d → d ≤ v → 0 ≤ ∫ x in c..d, f x :=
    fun hc hcd hd => by
      have := integral_mono_on_of_le_Ioo hcd intervalIntegrable_const (hsub hc hcd hd)
        (fun x hx => h0 x ⟨hc.trans_lt hx.1, hx.2.trans_le hd⟩)
      simpa using this
  rw [← integral_add_adjacent_intervals (hsub le_rfl hua (hab.le.trans hbv))
      (hsub hua (hab.le.trans hbv) le_rfl),
    ← integral_add_adjacent_intervals (hsub hua hab.le hbv) (hsub (hua.trans hab.le) hbv le_rfl)]
  have h1 := hnn le_rfl hua (hab.le.trans hbv)
  have h2 := intervalIntegral_pos_of_pos_on (hsub hua hab.le hbv) hpos hab
  have h3 := hnn (hua.trans hab.le) hbv le_rfl
  linarith

-- With `m = (τ + τ')/2`, the difference of the integrals at `θ` and at `c` splits at `m`.
private theorem integral_sub_integral_eq (hμ : Integrable id μ) {τ τ' : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) (hlt : τ < τ') (c θ : ℝ) :
    (∫ ω in τ..τ', |cdfQuantile μ ω - θ|) - ∫ ω in τ..τ', |cdfQuantile μ ω - c| =
      (∫ ω in τ..(τ + τ') / 2, (|cdfQuantile μ ω - θ| - |cdfQuantile μ ω - c| - (θ - c))) +
        ∫ ω in (τ + τ') / 2..τ', (|cdfQuantile μ ω - θ| - |cdfQuantile μ ω - c| - (c - θ)) := by
  have hm : (τ + τ') / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ'.2]⟩
  have hI := fun a b (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) =>
    (intervalIntegrable_abs_cdfQuantile_sub hμ ha hb θ).sub
      (intervalIntegrable_abs_cdfQuantile_sub hμ ha hb c)
  rw [← integral_sub (intervalIntegrable_abs_cdfQuantile_sub hμ hτ hτ' θ)
      (intervalIntegrable_abs_cdfQuantile_sub hμ hτ hτ' c),
    ← integral_add_adjacent_intervals (hI _ _ hτ hm) (hI _ _ hm hτ'),
    integral_sub (hI _ _ hτ hm) intervalIntegrable_const,
    integral_sub (hI _ _ hm hτ') intervalIntegrable_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

-- If `F⁻¹ ≤ c` on `(τ, m)` and `c ≤ F⁻¹` on `(m, τ')`, with `m = (τ + τ')/2`, then the two
-- integrands of `integral_sub_integral_eq` are nonnegative on their open intervals.
omit [IsProbabilityMeasure μ] in
private theorem nonneg_left {τ τ' c θ : ℝ}
    (hc₁ : ∀ ω ∈ Ioo τ ((τ + τ') / 2), cdfQuantile μ ω ≤ c) :
    ∀ ω ∈ Ioo τ ((τ + τ') / 2),
      0 ≤ |cdfQuantile μ ω - θ| - |cdfQuantile μ ω - c| - (θ - c) :=
  fun ω hω => by linarith [sub_le_of_le (hc₁ ω hω) θ]

omit [IsProbabilityMeasure μ] in
private theorem nonneg_right {τ τ' c θ : ℝ}
    (hc₂ : ∀ ω ∈ Ioo ((τ + τ') / 2) τ', c ≤ cdfQuantile μ ω) :
    ∀ ω ∈ Ioo ((τ + τ') / 2) τ',
      0 ≤ |cdfQuantile μ ω - θ| - |cdfQuantile μ ω - c| - (c - θ) :=
  fun ω hω => by linarith [sub_le_of_ge (hc₂ ω hω) θ]

-- The integrands are interval integrable on their intervals.
private theorem intervalIntegrable_diff (hμ : Integrable id μ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (c θ k : ℝ) :
    IntervalIntegrable (fun ω => |cdfQuantile μ ω - θ| - |cdfQuantile μ ω - c| - k) volume a b :=
  ((intervalIntegrable_abs_cdfQuantile_sub hμ ha hb θ).sub
    (intervalIntegrable_abs_cdfQuantile_sub hμ ha hb c)).sub intervalIntegrable_const

-- A center `c` with `F⁻¹ ≤ c` on `(τ, m)` and `c ≤ F⁻¹` on `(m, τ')` minimizes the integral.
private theorem integral_le_of_split (hμ : Integrable id μ) {τ τ' : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) (hlt : τ < τ') {c : ℝ}
    (hc₁ : ∀ ω ∈ Ioo τ ((τ + τ') / 2), cdfQuantile μ ω ≤ c)
    (hc₂ : ∀ ω ∈ Ioo ((τ + τ') / 2) τ', c ≤ cdfQuantile μ ω) (θ : ℝ) :
    ∫ ω in τ..τ', |cdfQuantile μ ω - c| ≤ ∫ ω in τ..τ', |cdfQuantile μ ω - θ| := by
  have hm : (τ + τ') / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ'.2]⟩
  have h := integral_sub_integral_eq hμ hτ hτ' hlt c θ
  have h1 := integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
    (intervalIntegrable_diff hμ hτ hm c θ (θ - c)) (nonneg_left (θ := θ) hc₁)
  have h2 := integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
    (intervalIntegrable_diff hμ hm hτ' c θ (c - θ)) (nonneg_right (θ := θ) hc₂)
  simp only [intervalIntegral.integral_zero] at h1 h2
  linarith

-- Strictly, when the second integrand is positive on a nonempty `(a, b) ⊆ (m, τ')`.
private theorem integral_lt_of_split_right (hμ : Integrable id μ) {τ τ' : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) (hlt : τ < τ') {c θ a b : ℝ}
    (hc₁ : ∀ ω ∈ Ioo τ ((τ + τ') / 2), cdfQuantile μ ω ≤ c)
    (hc₂ : ∀ ω ∈ Ioo ((τ + τ') / 2) τ', c ≤ cdfQuantile μ ω)
    (ha : (τ + τ') / 2 ≤ a) (hab : a < b) (hb : b ≤ τ')
    (hpos : ∀ ω ∈ Ioo a b, c - θ < |cdfQuantile μ ω - θ| - |cdfQuantile μ ω - c|) :
    ∫ ω in τ..τ', |cdfQuantile μ ω - c| < ∫ ω in τ..τ', |cdfQuantile μ ω - θ| := by
  have hm : (τ + τ') / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ'.2]⟩
  have h := integral_sub_integral_eq hμ hτ hτ' hlt c θ
  have h1 := integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
    (intervalIntegrable_diff hμ hτ hm c θ (θ - c)) (nonneg_left (θ := θ) hc₁)
  have h2 := integral_pos_of_nonneg_of_pos_on (intervalIntegrable_diff hμ hm hτ' c θ (c - θ))
    ha hab hb (nonneg_right (θ := θ) hc₂) (fun ω hω => by linarith [hpos ω hω])
  simp only [intervalIntegral.integral_zero] at h1
  linarith

-- Strictly, when the first integrand is positive on a nonempty `(a, b) ⊆ (τ, m)`.
private theorem integral_lt_of_split_left (hμ : Integrable id μ) {τ τ' : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) (hlt : τ < τ') {c θ a b : ℝ}
    (hc₁ : ∀ ω ∈ Ioo τ ((τ + τ') / 2), cdfQuantile μ ω ≤ c)
    (hc₂ : ∀ ω ∈ Ioo ((τ + τ') / 2) τ', c ≤ cdfQuantile μ ω)
    (ha : τ ≤ a) (hab : a < b) (hb : b ≤ (τ + τ') / 2)
    (hpos : ∀ ω ∈ Ioo a b, θ - c < |cdfQuantile μ ω - θ| - |cdfQuantile μ ω - c|) :
    ∫ ω in τ..τ', |cdfQuantile μ ω - c| < ∫ ω in τ..τ', |cdfQuantile μ ω - θ| := by
  have hm : (τ + τ') / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ'.2]⟩
  have h := integral_sub_integral_eq hμ hτ hτ' hlt c θ
  have h1 := integral_pos_of_nonneg_of_pos_on (intervalIntegrable_diff hμ hτ hm c θ (θ - c))
    ha hab hb (nonneg_left (θ := θ) hc₁) (fun ω hω => by linarith [hpos ω hω])
  have h2 := integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
    (intervalIntegrable_diff hμ hm hτ' c θ (c - θ)) (nonneg_right (θ := θ) hc₂)
  simp only [intervalIntegral.integral_zero] at h2
  linarith

-- Points of `(τ, m)` and `(m, τ')` are levels in `(0, 1)`.
private theorem mem_Ioo_of_left {τ τ' ω : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1)
    (hω : ω ∈ Ioo τ ((τ + τ') / 2)) : ω ∈ Ioo (0 : ℝ) 1 :=
  ⟨hτ.1.trans_lt hω.1, by linarith [hω.2, hτ'.2, hω.1]⟩

private theorem mem_Ioo_of_right {τ τ' ω : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1)
    (hω : ω ∈ Ioo ((τ + τ') / 2) τ') : ω ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hω.1, hτ.1, hω.2], hω.2.trans_le hτ'.2⟩

/-- **Quantile midpoints minimize the 1-Wasserstein error on an interval.** Let $F$ be the
cumulative distribution function of a probability distribution on $\mathbb{R}$ with bounded first
moment, let $F^{-1}$ be its inverse, the quantile function, and let $\tau, \tau' \in [0, 1]$ with
$\tau < \tau'$. Then $F^{-1}((\tau + \tau')/2)$ is a minimizer over $\theta \in \mathbb{R}$ of
$\int_\tau^{\tau'} \bigl\lvert F^{-1}(\omega) - \theta \bigr\rvert \, d\omega$, and if $F^{-1}$ is
continuous at $(\tau + \tau')/2$, then $F^{-1}((\tau + \tau')/2)$ is the unique minimizer. If $F$
is continuous, the set of $\theta \in \mathbb{R}$ minimizing this integral is
$\{\theta \in \mathbb{R} : F(\theta) = (\tau + \tau')/2\}$.

The distribution is a measure `μ` with `IsProbabilityMeasure μ`, its cumulative distribution
function is `cdf μ`, its quantile function is `cdfQuantile μ`, and the integral is the interval
integral. The hypothesis `hμ : Integrable id μ` is the bounded first moment: it makes
`ω ↦ |F⁻¹(ω) - θ|` integrable on `[0, 1]` (`intervalIntegrable_abs_cdfQuantile_sub`), so the
integral is that of an integrable function. The hypotheses `hτ`, `hτ'` and `hlt` are
`τ, τ' ∈ [0, 1]` and `τ < τ'`. The second and third conclusions are the two cases of the
statement, under the continuity of `F⁻¹` at `(τ + τ')/2` and the continuity of `F`.

Source: W. Dabney, M. Rowland, M. G. Bellemare and R. Munos, *Distributional Reinforcement
Learning With Quantile Regression*, AAAI 2018, Lemma 2 (p. 2895) and its proof (p. 2900). The
lemma's first sentence, which gives the set of minimizers, is stated here only for continuous
`F`. -/
theorem isMinOn_integral_abs_cdfQuantile_sub (hμ : Integrable id μ) {τ τ' : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) (hlt : τ < τ') :
    IsMinOn (fun θ => ∫ ω in τ..τ', |cdfQuantile μ ω - θ|) univ
        (cdfQuantile μ ((τ + τ') / 2)) ∧
      (ContinuousAt (cdfQuantile μ) ((τ + τ') / 2) →
        ∀ θ, IsMinOn (fun θ => ∫ ω in τ..τ', |cdfQuantile μ ω - θ|) univ θ →
          θ = cdfQuantile μ ((τ + τ') / 2)) ∧
      (Continuous (cdf μ) →
        {θ | IsMinOn (fun θ => ∫ ω in τ..τ', |cdfQuantile μ ω - θ|) univ θ} =
          {θ | cdf μ θ = (τ + τ') / 2}) := by
  set m := (τ + τ') / 2 with hm_def
  set θs := cdfQuantile μ m with hθs
  have hm : m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ'.2]⟩
  -- The quantile midpoint satisfies the two conditions of `integral_le_of_split`.
  have hs₁ : ∀ ω ∈ Ioo τ m, cdfQuantile μ ω ≤ θs := fun ω hω =>
    cdfQuantile_monoOn μ (mem_Ioo_of_left hτ hτ' hω) hm hω.2.le
  have hs₂ : ∀ ω ∈ Ioo m τ', θs ≤ cdfQuantile μ ω := fun ω hω =>
    cdfQuantile_monoOn μ hm (mem_Ioo_of_right hτ hτ' hω) hω.1.le
  have hmin : IsMinOn (fun θ => ∫ ω in τ..τ', |cdfQuantile μ ω - θ|) univ θs :=
    isMinOn_univ_iff.2 (integral_le_of_split hμ hτ hτ' hlt hs₁ hs₂)
  -- Below the quantile midpoint the strict inequality on the left, above it on the right.
  have hlt_of_lt : ∀ θ, θ < θs → (∃ a, τ ≤ a ∧ a < m ∧
      ∀ ω ∈ Ioo a m, θ < cdfQuantile μ ω) →
      (∫ ω in τ..τ', |cdfQuantile μ ω - θs|) < ∫ ω in τ..τ', |cdfQuantile μ ω - θ| := by
    rintro θ hθ ⟨a, ha, ham, hq⟩
    refine integral_lt_of_split_left hμ hτ hτ' hlt hs₁ hs₂ ha ham le_rfl fun ω hω => ?_
    have h1 := hq ω hω
    have h2 := hs₁ ω ⟨ha.trans_lt hω.1, hω.2⟩
    rw [abs_of_pos (sub_pos.2 h1), abs_of_nonpos (sub_nonpos.2 h2)]
    linarith
  have hlt_of_gt : ∀ θ, θs < θ → (∃ b, m < b ∧ b ≤ τ' ∧
      ∀ ω ∈ Ioo m b, cdfQuantile μ ω < θ) →
      (∫ ω in τ..τ', |cdfQuantile μ ω - θs|) < ∫ ω in τ..τ', |cdfQuantile μ ω - θ| := by
    rintro θ hθ ⟨b, hmb, hb, hq⟩
    refine integral_lt_of_split_right hμ hτ hτ' hlt hs₁ hs₂ le_rfl hmb hb fun ω hω => ?_
    have h1 := hq ω hω
    have h2 := hs₂ ω ⟨hω.1, hω.2.trans_le hb⟩
    rw [abs_of_neg (sub_neg.2 h1), abs_of_nonneg (sub_nonneg.2 h2)]
    linarith
  refine ⟨hmin, ?_, ?_⟩
  · -- Uniqueness when the quantile function is continuous at the midpoint.
    intro hcont θ hθmin
    by_contra hne
    have hθ := isMinOn_univ_iff.1 hθmin θs
    rcases lt_or_gt_of_ne hne with hlt' | hgt
    · obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont (θs - θ) (sub_pos.2 hlt')
      refine absurd hθ (not_le.2 (hlt_of_lt θ hlt' ⟨max τ (m - δ / 2), le_max_left _ _,
        max_lt (by linarith) (by linarith), fun ω hω => ?_⟩))
      have hd : dist ω m < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith [hω.2])]
        linarith [le_max_right τ (m - δ / 2), hω.1]
      have := hδ' hd
      rw [Real.dist_eq] at this
      linarith [neg_abs_le (cdfQuantile μ ω - θs)]
    · obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont (θ - θs) (sub_pos.2 hgt)
      refine absurd hθ (not_le.2 (hlt_of_gt θ hgt ⟨min τ' (m + δ / 2),
        lt_min (by linarith) (by linarith), min_le_left _ _, fun ω hω => ?_⟩))
      have hd : dist ω m < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith [hω.1])]
        linarith [min_le_right τ' (m + δ / 2), hω.2]
      have := hδ' hd
      rw [Real.dist_eq] at this
      linarith [le_abs_self (cdfQuantile μ ω - θs)]
  · -- The set of minimizers when the cumulative distribution function is continuous.
    intro hF
    have hFs : cdf μ θs = m := cdf_cdfQuantile_eq_of_continuous μ hF hm
    ext θ
    simp only [mem_ofPred_eq]
    constructor
    · intro hθmin
      have hθ := isMinOn_univ_iff.1 hθmin θs
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt
      · -- `F(θ) < m`: then `θ < F⁻¹(m)`, and `F⁻¹ > θ` on `(max τ F(θ), m)`.
        have hθlt : θ < θs := by
          by_contra hle
          exact absurd (hFs ▸ monotone_cdf μ (not_lt.1 hle)) (not_le.2 hlt')
        refine absurd hθ (not_le.2 (hlt_of_lt θ hθlt ⟨max τ (cdf μ θ), le_max_left _ _,
          max_lt (by linarith) hlt', fun ω hω => ?_⟩))
        have hω' : ω ∈ Ioo (0 : ℝ) 1 :=
          mem_Ioo_of_left hτ hτ' ⟨(le_max_left _ _).trans_lt hω.1, hω.2⟩
        by_contra hle
        exact absurd ((cdfQuantile_le_iff μ hω').1 (not_lt.1 hle))
          (not_le.2 ((le_max_right _ _).trans_lt hω.1))
      · -- `F(θ) > m`: then `θ > F⁻¹(m)`, and `F⁻¹ < θ` on `(m, min τ' F(θ))`.
        have hθge : θs ≤ θ := (cdfQuantile_le_iff μ hm).2 hgt.le
        have hθgt : θs < θ := lt_of_le_of_ne hθge fun h => by
          rw [← h, hFs] at hgt
          exact lt_irrefl _ hgt
        refine absurd hθ (not_le.2 (hlt_of_gt θ hθgt ⟨min τ' (cdf μ θ),
          lt_min (by linarith) hgt, min_le_left _ _, fun ω hω => ?_⟩))
        have hω' : ω ∈ Ioo (0 : ℝ) 1 :=
          mem_Ioo_of_right hτ hτ' ⟨hω.1, hω.2.trans_le (min_le_left _ _)⟩
        have hωF : ω < cdf μ θ := hω.2.trans_le (min_le_right _ _)
        have hle : cdfQuantile μ ω ≤ θ := (cdfQuantile_le_iff μ hω').2 hωF.le
        refine lt_of_le_of_ne hle fun heq => ?_
        have := cdf_cdfQuantile_eq_of_continuous μ hF hω'
        rw [heq] at this
        exact absurd this hωF.ne'
    · intro hFθ
      refine isMinOn_univ_iff.2 (integral_le_of_split hμ hτ hτ' hlt (fun ω hω => ?_)
        (fun ω hω => ?_))
      · exact (cdfQuantile_le_iff μ (mem_Ioo_of_left hτ hτ' hω)).2 (hFθ ▸ hω.2.le)
      · by_contra hle
        exact absurd ((cdfQuantile_le_iff μ (mem_Ioo_of_right hτ hτ' hω)).1 (not_le.1 hle).le)
          (not_le.2 (hFθ ▸ hω.1))

end Midpoint

end Cslib.MachineLearning.QuantileRegression
