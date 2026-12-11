/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.FiellerRatio
public import MathlibExt.Probability.Quantile
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fieller's interval and the delta-method variance of a ratio estimate

Let $\hat\beta_Y$ and $\hat\beta_X$ be estimates of $\beta_Y$ and $\beta_X \ne 0$, with variances
$v_{YY}$ and $v_{XX}$ and covariance $v_{XY}$, and let $\hat\theta = \hat\beta_Y / \hat\beta_X$
estimate the ratio $\theta = \beta_Y / \beta_X$, as the instrumental-variable ratio estimate does
for the associations of one instrument with an outcome and an exposure. Fieller's confidence set
for $\theta$ at the critical value $z > 0$ is

$$\mathcal C = \{\theta : (\hat\beta_Y - \theta\hat\beta_X)^2 \le
  z^2 (v_{YY} - 2\theta v_{XY} + \theta^2 v_{XX})\}$$

(`fiellerSet`). This module gives its explicit form for a positive semidefinite covariance, in
each sign case of its quadratic coefficient, its exact level $1 - \alpha$ under a bivariate normal
law when $\hat\beta_Y - \theta\hat\beta_X$ has positive variance, and the delta-method variance of
$\hat\theta$ as the variance of a first-order expansion.

## Main results

* `fiellerSet_explicit_shape`: with $A = \hat\beta_X^2 - z^2 v_{XX}$,
  $B = \hat\beta_Y\hat\beta_X - z^2 v_{XY}$ and $D = \hat\beta_Y^2 - z^2 v_{YY}$, Fieller's set is
  the solution set of $A\theta^2 - 2B\theta + D \le 0$; for a positive semidefinite covariance,
  $A > 0$ exactly when $|\hat\beta_X| > z\sqrt{v_{XX}}$, and the set is the interval with
  endpoints $(B \pm \sqrt{B^2 - AD})/A$ containing $\hat\theta$ if $A > 0$, the complement of the
  open interval between them or the whole line if $A < 0$, and a half-line, the whole line or the
  empty set if $A = 0$.
* `measureReal_mem_fiellerSet_cdfQuantile`: under a bivariate normal law, the statistic
  $\hat\beta_Y - t\hat\beta_X$ has mean $\beta_Y - t\beta_X$; a point $t$ at which this statistic
  has positive variance lies in Fieller's set at the standard normal quantile $z_{1-\alpha/2}$
  exactly when the standardized statistic is at most $z_{1-\alpha/2}$; and, when the statistic
  at $t = \beta_Y / \beta_X$ has positive variance, the set contains $\beta_Y / \beta_X$ with
  probability exactly $1 - \alpha$.
* `variance_firstOrderExpansion_div`: the first-order expansion of $(y, x) \mapsto y / x$ at
  $(y_0, x_0)$, applied to a random pair $(Y, X)$, has variance
  $\operatorname{Var} Y/x_0^2 + y_0^2 \operatorname{Var} X/x_0^4 -
  2 y_0 \operatorname{Cov}(Y, X)/x_0^3$, without the last term when $Y$ and $X$ are independent.

## Implementation notes

* The module builds on `fiellerSet`, `fiellerSet_shape` and `measureReal_mem_fiellerSet`, in the
  namespace `WantedExt.Probability.Statistics.FiellerRatioWanted`; its own results are in
  `ProbabilityTheory`.
* The first-order expansion is written with a derivative of $(y, x) \mapsto y / x$ at
  $(y_0, x_0)$ (`HasFDerivAt`), which is unique; it is evaluated along the two coordinate lines.
* At $(y_0, x_0) = (\hat\beta_Y, \hat\beta_X)$, for a pair $(Y, X)$ with variances $v_{YY}$ and
  $v_{XX}$ and covariance $v_{XY}$, the variance in `variance_firstOrderExpansion_div` is the square
  of the delta-method standard error of the ratio estimate $\hat\beta_Y / \hat\beta_X$ in the
  source's equation (4).
* The level $1 - \alpha$ in `measureReal_mem_fiellerSet_cdfQuantile` comes from
  `measureReal_mem_fiellerSet`. The level when the estimates are only approximately normal or
  their variances are estimated is not stated.

## References

* S. Burgess, D. S. Small and S. G. Thompson, "A review of instrumental variable estimators for
  Mendelian randomization", *Statistical Methods in Medical Research* 26 (2017), 2333–2355,
  §3.4.1 (equation (4)) and §3.4.2.
* E. C. Fieller, "Some problems in interval estimation", *J. R. Statist. Soc. B* 16 (1954),
  175–185 (not read).
-/

@[expose] public section

open MeasureTheory
open WantedExt.Probability.Statistics.FiellerRatioWanted
  (fiellerSet fiellerSet_shape measureReal_mem_fiellerSet)

namespace ProbabilityTheory

/-- **Explicit shape of Fieller's set.** Let $a$ and $b$ be real, let $v_{aa} \ge 0$,
$v_{bb} \ge 0$ and $v_{ab}^2 \le v_{aa} v_{bb}$ (a positive semidefinite covariance), let $z > 0$,
and let $A = b^2 - z^2 v_{bb}$, $B = ab - z^2 v_{ab}$ and $D = a^2 - z^2 v_{aa}$. Then:

1. Fieller's set $\{\theta : (a - \theta b)^2 \le z^2 (v_{aa} - 2\theta v_{ab} + \theta^2 v_{bb})\}$
   is $\{\theta : A\theta^2 - 2B\theta + D \le 0\}$;
2. $A > 0$ if and only if $|b| > z\sqrt{v_{bb}}$;
3. if $A > 0$, then $B^2 - AD \ge 0$, the set contains $a / b$, and it is the closed interval
   $[(B - \sqrt{B^2 - AD})/A,\ (B + \sqrt{B^2 - AD})/A]$;
4. if $A < 0$ and $B^2 - AD > 0$, then $(B + \sqrt{B^2 - AD})/A < (B - \sqrt{B^2 - AD})/A$ and the
   set is the complement of the open interval between them; if $A < 0$ and $B^2 - AD \le 0$, the
   set is the whole real line;
5. if $A = 0$, the set is $[D/(2B), \infty)$ if $B > 0$ and $(-\infty, D/(2B)]$ if $B < 0$; if
   $A = 0$ and $B = 0$, it is the whole real line when $D \le 0$, and when $D > 0$ it is empty,
   $b = 0$ and $v_{bb} = 0$.

Source: S. Burgess, D. S. Small and S. G. Thompson, *Statistical Methods in Medical Research* 26
(2017), 2333–2355, §3.4.2, which lists, for normally distributed estimates, the three forms of
Fieller's interval (a closed interval, the union of two closed half-lines, an unbounded interval).
The quadratic, the endpoints, the criteria and the case $A = 0$ are derived here. -/
theorem fiellerSet_explicit_shape (a b vaa vab vbb z A B D : ℝ) (hvaa : 0 ≤ vaa)
    (hvbb : 0 ≤ vbb) (hpsd : vab ^ 2 ≤ vaa * vbb) (hz : 0 < z) (hA : A = b ^ 2 - z ^ 2 * vbb)
    (hB : B = a * b - z ^ 2 * vab) (hD : D = a ^ 2 - z ^ 2 * vaa) :
    fiellerSet a b vaa vab vbb z = {θ | A * θ ^ 2 - 2 * B * θ + D ≤ 0} ∧
      (0 < A ↔ z * √vbb < |b|) ∧
      (0 < A → 0 ≤ B ^ 2 - A * D ∧ a / b ∈ fiellerSet a b vaa vab vbb z ∧
        fiellerSet a b vaa vab vbb z =
          Set.Icc ((B - √(B ^ 2 - A * D)) / A) ((B + √(B ^ 2 - A * D)) / A)) ∧
      (A < 0 →
        (0 < B ^ 2 - A * D →
          (B + √(B ^ 2 - A * D)) / A < (B - √(B ^ 2 - A * D)) / A ∧
            fiellerSet a b vaa vab vbb z =
              (Set.Ioo ((B + √(B ^ 2 - A * D)) / A) ((B - √(B ^ 2 - A * D)) / A))ᶜ) ∧
        (B ^ 2 - A * D ≤ 0 → fiellerSet a b vaa vab vbb z = Set.univ)) ∧
      (A = 0 →
        (0 < B → fiellerSet a b vaa vab vbb z = Set.Ici (D / (2 * B))) ∧
        (B < 0 → fiellerSet a b vaa vab vbb z = Set.Iic (D / (2 * B))) ∧
        (B = 0 → (D ≤ 0 → fiellerSet a b vaa vab vbb z = Set.univ) ∧
          (0 < D → fiellerSet a b vaa vab vbb z = ∅ ∧ b = 0 ∧ vbb = 0))) := by
  have hmem (θ : ℝ) :
      θ ∈ fiellerSet a b vaa vab vbb z ↔ A * θ ^ 2 - 2 * B * θ + D ≤ 0 := by
    have key : A * θ ^ 2 - 2 * B * θ + D =
        (a - θ * b) ^ 2 - z ^ 2 * (vaa - 2 * θ * vab + θ ^ 2 * vbb) := by
      rw [hA, hB, hD]
      ring
    change (a - θ * b) ^ 2 ≤ z ^ 2 * (vaa - 2 * θ * vab + θ ^ 2 * vbb) ↔ _
    rw [key, sub_nonpos]
  have hset : fiellerSet a b vaa vab vbb z = {θ | A * θ ^ 2 - 2 * B * θ + D ≤ 0} :=
    Set.ext hmem
  -- `A (A θ² - 2 B θ + D) = (A θ - B)² - (B² - A D)`.
  have hsq (θ : ℝ) : A * (A * θ ^ 2 - 2 * B * θ + D) = (A * θ - B) ^ 2 - (B ^ 2 - A * D) := by
    ring
  refine ⟨hset, ?_, fun hApos => ?_, fun hAneg => ⟨fun hΔ => ?_, fun hΔ => ?_⟩,
    fun hA0 => ⟨fun hBpos => ?_, fun hBneg => ?_, fun hB0 => ⟨fun hD0 => ?_, fun hD0 => ?_⟩⟩⟩
  · -- `0 < A ↔ z √v_bb < |b|`
    have hs : (z * √vbb) ^ 2 = z ^ 2 * vbb := by rw [mul_pow, Real.sq_sqrt hvbb]
    have hnn : 0 ≤ z * √vbb := mul_nonneg hz.le (Real.sqrt_nonneg _)
    rw [hA, sub_pos, ← hs, sq_lt_sq, abs_of_nonneg hnn]
  · -- `A > 0`
    have hlt : z ^ 2 * vbb < b ^ 2 := by rw [hA] at hApos; linarith
    obtain ⟨l, u, -, hIcc, hratio⟩ := (fiellerSet_shape a b vaa vab vbb z hvaa hvbb hpsd hz).1 hlt
    have hab : a / b ∈ fiellerSet a b vaa vab vbb z := hIcc ▸ hratio
    have hΔ : 0 ≤ B ^ 2 - A * D := by
      have h1 := (hmem _).1 hab
      have h2 := hsq (a / b)
      nlinarith [sq_nonneg (A * (a / b) - B), mul_nonpos_of_nonneg_of_nonpos hApos.le h1]
    refine ⟨hΔ, hab, Set.ext fun θ => ?_⟩
    rw [hmem, Set.mem_Icc, div_le_iff₀ hApos, le_div_iff₀ hApos]
    have hiff : A * θ ^ 2 - 2 * B * θ + D ≤ 0 ↔ |A * θ - B| ≤ √(B ^ 2 - A * D) := by
      rw [Real.le_sqrt (abs_nonneg _) hΔ, sq_abs]
      constructor
      · intro h
        nlinarith [hsq θ, mul_nonpos_of_nonneg_of_nonpos hApos.le h]
      · intro h
        by_contra hc
        push Not at hc
        nlinarith [hsq θ, mul_pos hApos hc]
    rw [hiff, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · -- `A < 0` and `B² - A D > 0`
    have hr : 0 < √(B ^ 2 - A * D) := Real.sqrt_pos.2 hΔ
    have hrsq : √(B ^ 2 - A * D) ^ 2 = B ^ 2 - A * D := Real.sq_sqrt hΔ.le
    refine ⟨div_lt_div_of_neg_of_lt hAneg (by linarith), Set.ext fun θ => ?_⟩
    rw [hmem, Set.mem_compl_iff, Set.mem_Ioo, div_lt_iff_of_neg hAneg, lt_div_iff_of_neg hAneg]
    have hiff : A * θ ^ 2 - 2 * B * θ + D ≤ 0 ↔ √(B ^ 2 - A * D) ≤ |A * θ - B| := by
      rw [← sq_le_sq₀ hr.le (abs_nonneg _), sq_abs, hrsq]
      constructor
      · intro h
        nlinarith [hsq θ, mul_nonneg_of_nonpos_of_nonpos hAneg.le h]
      · intro h
        by_contra hc
        push Not at hc
        nlinarith [hsq θ, mul_neg_of_neg_of_pos hAneg hc]
    rw [hiff, ← not_lt, abs_lt]
    constructor <;> intro h hc <;> apply h <;> constructor <;> linarith [hc.1, hc.2]
  · -- `A < 0` and `B² - A D ≤ 0`
    refine Set.eq_univ_of_forall fun θ => (hmem θ).2 ?_
    by_contra hc
    push Not at hc
    nlinarith [hsq θ, mul_neg_of_neg_of_pos hAneg hc, sq_nonneg (A * θ - B)]
  · -- `A = 0`, `B > 0`
    ext θ
    rw [hmem, Set.mem_Ici, div_le_iff₀ (by positivity), hA0]
    constructor <;> intro h <;> nlinarith
  · -- `A = 0`, `B < 0`
    ext θ
    rw [hmem, Set.mem_Iic, le_div_iff_of_neg (by linarith), hA0]
    constructor <;> intro h <;> nlinarith
  · -- `A = 0`, `B = 0`, `D ≤ 0`
    refine Set.eq_univ_of_forall fun θ => (hmem θ).2 ?_
    rw [hA0, hB0]
    linarith
  · -- `A = 0`, `B = 0`, `D > 0`
    have hempty : fiellerSet a b vaa vab vbb z = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun θ hθ => ?_
      have h := (hmem θ).1 hθ
      rw [hA0, hB0] at h
      linarith
    have e1 : b ^ 2 = z ^ 2 * vbb := by rw [hA] at hA0; linarith
    have e2 : a * b = z ^ 2 * vab := by rw [hB] at hB0; linarith
    have hz2 : 0 < z ^ 2 := by positivity
    -- `(a b)² = z⁴ v_ab² ≤ z⁴ v_aa v_bb = z² v_aa b²`, and with it `b² D ≤ 0`.
    have hle : (a * b) ^ 2 ≤ z ^ 2 * vaa * b ^ 2 := by
      rw [e2, e1]
      have := mul_le_mul_of_nonneg_left hpsd (pow_nonneg hz2.le 2)
      nlinarith
    have hbD : b ^ 2 * D ≤ 0 := by rw [hD]; nlinarith
    have hb2 : b ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hc hD0]
    have hb : b = 0 := by nlinarith [sq_nonneg b]
    have hv : vbb = 0 := by
      rw [hb] at e1
      have : z ^ 2 * vbb = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hz2.ne'
      · exact h
    exact ⟨hempty, hb, hv⟩

/-- **Exact level of Fieller's set.** Let $\mu$ be a probability measure on a measurable space
$\Omega$, and let the pair of estimates $(\hat\beta_Y, \hat\beta_X) : \Omega \to \mathbb R^2$ have
a Gaussian law under $\mu$, with means $\beta_Y$ and $\beta_X \ne 0$,
$\operatorname{Var}\hat\beta_Y = v_{YY}$, $\operatorname{Var}\hat\beta_X = v_{XX}$ and
$\operatorname{Cov}(\hat\beta_Y, \hat\beta_X) = v_{XY}$. Let
$V(t) = v_{YY} - 2t v_{XY} + t^2 v_{XX}$ for real $t$, let $\theta = \beta_Y / \beta_X$ with
$V(\theta) > 0$, let $0 < \alpha < 1$, and let $z = z_{1-\alpha/2}$ be the
$(1 - \alpha/2)$-quantile of the standard normal law (`cdfQuantile`). Then:

1. for every real $t$, the statistic $\hat\beta_Y - t\hat\beta_X$ has mean $\beta_Y - t\beta_X$;
2. for every outcome and every real $t$ with $V(t) > 0$, Fieller's set
   $\{\theta' : (\hat\beta_Y - \theta'\hat\beta_X)^2 \le z^2 V(\theta')\}$ contains $t$ if and
   only if $|\hat\beta_Y - t\hat\beta_X| / \sqrt{V(t)} \le z$;
3. Fieller's set contains $\theta$ with probability exactly $1 - \alpha$.

Source: S. Burgess, D. S. Small and S. G. Thompson, *Statistical Methods in Medical Research* 26
(2017), 2333–2355, §3.4.2, which takes the two estimates to be normally distributed and computes
confidence intervals for the ratio by Fieller's theorem. The level $1 - \alpha$ is derived
here. -/
theorem measureReal_mem_fiellerSet_cdfQuantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a b : Ω → ℝ) (hG : HasGaussianLaw (fun ω => (a ω, b ω)) μ)
    (vaa vab vbb θ α : ℝ) (hvaa : Var[a; μ] = vaa) (hvbb : Var[b; μ] = vbb)
    (hvab : cov[a, b; μ] = vab) (hb : ∫ ω, b ω ∂μ ≠ 0)
    (hθ : θ = (∫ ω, a ω ∂μ) / ∫ ω, b ω ∂μ) (hV : 0 < vaa - 2 * θ * vab + θ ^ 2 * vbb)
    (hα : α ∈ Set.Ioo 0 1) :
    (∀ t : ℝ, ∫ ω, (a ω - t * b ω) ∂μ = ∫ ω, a ω ∂μ - t * ∫ ω, b ω ∂μ) ∧
      (∀ ω t, 0 < vaa - 2 * t * vab + t ^ 2 * vbb →
        (t ∈ fiellerSet (a ω) (b ω) vaa vab vbb (cdfQuantile (gaussianReal 0 1) (1 - α / 2)) ↔
          |a ω - t * b ω| / √(vaa - 2 * t * vab + t ^ 2 * vbb) ≤
            cdfQuantile (gaussianReal 0 1) (1 - α / 2))) ∧
      μ.real {ω | θ ∈ fiellerSet (a ω) (b ω) vaa vab vbb
        (cdfQuantile (gaussianReal 0 1) (1 - α / 2))} = 1 - α := by
  have hu : 1 - α / 2 ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hz : 0 < cdfQuantile (gaussianReal 0 1) (1 - α / 2) := cdfQuantile_gaussianReal_pos hu
  refine ⟨fun t => ?_, fun ω t ht => ?_, ?_⟩
  · rw [integral_sub hG.fst.integrable (hG.snd.integrable.const_mul t), integral_const_mul]
  · set z := cdfQuantile (gaussianReal 0 1) (1 - α / 2)
    set V := vaa - 2 * t * vab + t ^ 2 * vbb
    have hs : 0 < √V := Real.sqrt_pos.2 ht
    have hsq : √V ^ 2 = V := Real.sq_sqrt ht.le
    change (a ω - t * b ω) ^ 2 ≤ z ^ 2 * V ↔ _
    rw [div_le_iff₀ hs]
    constructor
    · intro h
      have h2 : |a ω - t * b ω| ^ 2 ≤ (z * √V) ^ 2 := by rw [sq_abs, mul_pow, hsq]; exact h
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hz.le hs.le)).1 h2
    · intro h
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs, mul_pow, hsq] at h2
  have hmean : ∫ ω, a ω ∂μ = θ * ∫ ω, b ω ∂μ := by rw [hθ, div_mul_cancel₀ _ hb]
  rw [measureReal_mem_fiellerSet μ a b hG vaa vab vbb θ _ hvaa hvbb hvab hmean hV hz]
  set z := cdfQuantile (gaussianReal 0 1) (1 - α / 2)
  have hcdf : cdf (gaussianReal 0 1) z = 1 - α / 2 :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero)
      ⟨by linarith [hu.1], hu.2⟩
  have hIio : (gaussianReal 0 1).real (Set.Iio (-z)) = cdf (gaussianReal 0 1) (-z) := by
    rw [measureReal_Iio_gaussianReal 0 (-z) one_ne_zero]
    simp
  have hdiff : Set.Iic z \ Set.Iio (-z) = Set.Icc (-z) z := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_Icc, not_lt]
    tauto
  rw [← hdiff, measureReal_sdiff (Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.2
    (by linarith))) measurableSet_Iio, ← cdf_eq_real, hIio, cdf_gaussianReal_neg, hcdf]
  ring

/-- **Delta-method variance of a ratio as the variance of a first-order expansion.** Let $\mu$ be
a probability measure, let $Y$ and $X$ be square-integrable real random variables, let $(y_0, x_0)$
be a point with $x_0 \ne 0$, and let $L$ be the derivative of $(y, x) \mapsto y / x$ at
$(y_0, x_0)$. Then:

1. the first-order expansion $y_0 / x_0 + L(Y - y_0, X - x_0)$ of $Y / X$ at $(y_0, x_0)$ has
   variance $\operatorname{Var} Y / x_0^2 + y_0^2 \operatorname{Var} X / x_0^4 -
   2 y_0 \operatorname{Cov}(Y, X) / x_0^3$;
2. if $Y$ and $X$ are independent, this variance is
   $\operatorname{Var} Y / x_0^2 + y_0^2 \operatorname{Var} X / x_0^4$.

Source: S. Burgess, D. S. Small and S. G. Thompson, *Statistical Methods in Medical Research* 26
(2017), 2333–2355, §3.4.1, equation (4), which gives the square root of this expression, at the
two estimates with their variances and covariance, as the asymptotic standard error of the ratio
estimate, from the first terms of the delta method, and omits its last term for uncorrelated
estimates. The statement as the variance of the first-order expansion is derived here. -/
theorem variance_firstOrderExpansion_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y X : Ω → ℝ) (hY : MemLp Y 2 μ) (hX : MemLp X 2 μ) (y₀ x₀ : ℝ)
    (hx₀ : x₀ ≠ 0) (L : ℝ × ℝ →L[ℝ] ℝ)
    (hL : HasFDerivAt (fun p : ℝ × ℝ => p.1 / p.2) L (y₀, x₀)) :
    Var[fun ω => y₀ / x₀ + L ((Y ω, X ω) - (y₀, x₀)); μ] =
        Var[Y; μ] / x₀ ^ 2 + y₀ ^ 2 * Var[X; μ] / x₀ ^ 4 - 2 * y₀ * cov[Y, X; μ] / x₀ ^ 3 ∧
      (IndepFun Y X μ → Var[fun ω => y₀ / x₀ + L ((Y ω, X ω) - (y₀, x₀)); μ] =
        Var[Y; μ] / x₀ ^ 2 + y₀ ^ 2 * Var[X; μ] / x₀ ^ 4) := by
  -- `L` along the first coordinate line.
  have hL1 : L (1, 0) = 1 / x₀ := by
    have hγ : HasDerivAt (fun t : ℝ => ((y₀ + t, x₀) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add y₀).prodMk (hasDerivAt_const (0 : ℝ) x₀)
    have hL' : HasFDerivAt (fun p : ℝ × ℝ => p.1 / p.2) L
        ((fun t : ℝ => ((y₀ + t, x₀) : ℝ × ℝ)) 0) := by simpa using hL
    have h1 := hL'.comp_hasDerivAt (0 : ℝ) hγ
    have h2 : HasDerivAt (fun t : ℝ => (y₀ + t) / x₀) (1 / x₀) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add y₀).div_const x₀
    exact h1.unique h2
  -- `L` along the second coordinate line.
  have hL2 : L (0, 1) = -y₀ / x₀ ^ 2 := by
    have hγ : HasDerivAt (fun t : ℝ => ((y₀, x₀ + t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) y₀).prodMk ((hasDerivAt_id (0 : ℝ)).const_add x₀)
    have hL' : HasFDerivAt (fun p : ℝ × ℝ => p.1 / p.2) L
        ((fun t : ℝ => ((y₀, x₀ + t) : ℝ × ℝ)) 0) := by simpa using hL
    have h1 := hL'.comp_hasDerivAt (0 : ℝ) hγ
    have h2 : HasDerivAt (fun t : ℝ => y₀ / (x₀ + t)) (-y₀ / x₀ ^ 2) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => x₀ + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add x₀
      have h4 := (h3.inv (by simpa using hx₀)).const_mul y₀
      convert h4 using 1
      · funext t
        simp [div_eq_mul_inv]
      · rw [add_zero]
        ring
    exact h1.unique h2
  have hLuv (u v : ℝ) : L (u, v) = u / x₀ - y₀ * v / x₀ ^ 2 := by
    have : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, hL1, hL2, smul_eq_mul, smul_eq_mul]
    ring
  have hfun : (fun ω => y₀ / x₀ + L ((Y ω, X ω) - (y₀, x₀))) =
      fun ω => (x₀⁻¹ * Y ω - y₀ / x₀ ^ 2 * X ω) + y₀ / x₀ := by
    funext ω
    rw [Prod.mk_sub_mk, hLuv]
    field_simp
    ring
  have hY' : MemLp (fun ω => x₀⁻¹ * Y ω) 2 μ := hY.const_mul _
  have hX' : MemLp (fun ω => y₀ / x₀ ^ 2 * X ω) 2 μ := hX.const_mul _
  have hvar : Var[fun ω => y₀ / x₀ + L ((Y ω, X ω) - (y₀, x₀)); μ] =
      Var[Y; μ] / x₀ ^ 2 + y₀ ^ 2 * Var[X; μ] / x₀ ^ 4 - 2 * y₀ * cov[Y, X; μ] / x₀ ^ 3 := by
    rw [hfun, variance_add_const (X := fun ω => x₀⁻¹ * Y ω - y₀ / x₀ ^ 2 * X ω)
      (hY'.sub hX').aestronglyMeasurable, variance_fun_sub hY' hX',
      variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right]
    field_simp
    ring
  refine ⟨hvar, fun hind => ?_⟩
  rw [hvar, hind.covariance_eq_zero hY hX]
  ring

end ProbabilityTheory
