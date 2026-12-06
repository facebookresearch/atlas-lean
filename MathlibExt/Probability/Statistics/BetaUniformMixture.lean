/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.TwoGroupsTesting
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.Distributions.BetaMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# The beta-uniform mixture of p-values and its log-likelihood-ratio score

The beta-uniform mixture models p-values on `(0, 1]` as a uniform noise component with weight
`lam` and a `Beta(a, 1)` signal component:

`f(x | lam, a) = lam + (1 - lam) a x^(a - 1)`, with `0 ≤ lam ≤ 1` and `0 < a < 1`.

It is the two-groups model `TwoGroupsModel` with null density the `Beta(1, 1)` (uniform) density
and non-null density the `Beta(a, 1)` density `a x^(a - 1)`. The parameters are fitted by
maximizing the log-likelihood `∑_l log f(x_l | lam, a)`. The log-likelihood ratio of signal to
noise at `x` is `log (a x^(a - 1))`; shifting it to vanish at a threshold `τ` gives the score

`S(x) = log (a x^(a - 1) / (a τ^(a - 1))) = (a - 1) (log x - log τ)`.

## Main definitions

* `bumDensity lam a x`: the mixture density `lam + (1 - lam) a x^(a - 1)`.
* `bumLogLik lam a x`: the log-likelihood `∑_l log (bumDensity lam a (x l))` of data `x`.
* `IsBUMMLE x lam a`: `(lam, a)` maximizes the log-likelihood over `[0, 1] × (0, 1)`.
* `bumModel lam a`: the mixture as a `TwoGroupsModel`.
* `bumScore a τ x`: the score `(a - 1) (log x - log τ)`.

## Main results

* `betaPDFReal_shape_one`: the `Beta(a, 1)` density is `a x^(a - 1)` on `(0, 1)`.
* `mixtureDensity_bumModel`, `bumModel_nullLaw_altLaw`: the two-groups model has mixture density
  `bumDensity` on `(0, 1)`, null law `Beta(1, 1)` and non-null law `Beta(a, 1)`.
* `bumDensity_pos`, `integral_bumDensity`: the density is positive on `(0, ∞)` and
  `∫₀ˣ f = lam x + (1 - lam) x^a`.
* `IsBUMMLE.nonneg_bumLogLik`: a maximum-likelihood estimate has nonnegative log-likelihood.
* `bumScore_eq_log_div`, `bumScore_eq_llr_sub`: the score is the shifted log-likelihood ratio.
* `bumScore_pos_iff`, `bumScore_neg_iff`: for `a < 1` the score is positive exactly when
  `x < τ` and negative exactly when `x > τ`.
* `tendsto_betaPDFReal_shape_nhds_one`, `tendsto_bumScore_nhds_one`: as `a → 1` the signal
  density tends to the uniform density and the score tends to `0`.
* `tendsto_bumScore_nhdsGT_zero`, `eventually_bumScore_pos_nhds_one`: as `τ → 0⁺` the score tends
  to `-∞`, and as `τ → 1` the score of every `x ∈ (0, 1)` becomes positive.
* `integral_bumScore`, `integral_bumScore_neg_iff`: under the uniform law the expected score is
  `(1 - a)(1 + log τ)`; for `a < 1` and `0 < τ` it is negative exactly when `τ < e⁻¹`.

## References

* M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar and T. Müller, *Identifying functional
  modules in protein–protein interaction networks: an integrated exact approach*,
  Bioinformatics 24 (2008), i223–i231, doi:10.1093/bioinformatics/btn161, Section 3.1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.TwoGroupsTesting

namespace MathlibExt.Probability.Statistics.BetaUniformMixture

/-- **Beta-uniform mixture density.** For a mixture weight `lam` and a shape parameter `a`,
`f(x | lam, a) = lam + (1 - lam) a x^(a - 1)` with Lean's real power `x ^ (a - 1)` (so
`0 ^ (a - 1) = 0` for `a ≠ 1`), defined for every real `x`; the model takes `0 < x ≤ 1`,
`0 ≤ lam ≤ 1` and `0 < a < 1`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
distribution of the P-values as the mixture of a uniform noise and a B(a, 1) signal component,
with mixture parameter λ and shape parameter a). -/
noncomputable def bumDensity (lam a x : ℝ) : ℝ :=
  lam + (1 - lam) * a * x ^ (a - 1)

/-- **Beta-uniform mixture log-likelihood.** For data `x : Fin m → ℝ`,
`∑_l log f(x_l | lam, a)`, the sum of `Real.log (bumDensity lam a (x l))` (Lean's `Real.log`, with
`log 0 = 0`).

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the log
likelihood of the mixture for given data x = x₁, …, xₙ). -/
noncomputable def bumLogLik {m : ℕ} (lam a : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ l, Real.log (bumDensity lam a (x l))

/-- **Maximum-likelihood estimate of the beta-uniform mixture.** `(lam, a)` is a
maximum-likelihood estimate for data `x` when `0 ≤ lam ≤ 1`, `0 < a < 1`, and
`bumLogLik lam' a' x ≤ bumLogLik lam a x` for every `lam'` with `0 ≤ lam' ≤ 1` and every `a'`
with `0 < a' < 1`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
maximum-likelihood estimates of the mixture parameter λ and the shape parameter a). -/
def IsBUMMLE {m : ℕ} (x : Fin m → ℝ) (lam a : ℝ) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 1 ∧ a ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ lam' ∈ Set.Icc (0 : ℝ) 1, ∀ a' ∈ Set.Ioo (0 : ℝ) 1, bumLogLik lam' a' x ≤ bumLogLik lam a x

/-- **Beta-uniform mixture as a two-groups model.** For `0 ≤ lam ≤ 1` and `0 < a`, the
two-groups model with prior null probability `lam`, null density the `Beta(1, 1)` density
`betaPDFReal 1 1` and non-null density the `Beta(a, 1)` density `betaPDFReal a 1`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (noise
B(1, 1) = uniform(0, 1), signal B(a, 1), mixture parameter λ); B. Efron, R. Tibshirani,
J. D. Storey and V. Tusher, *Empirical Bayes analysis of a microarray experiment*, J. Amer.
Statist. Assoc. 96 (2001), 1151–1160 (the two-groups model). -/
noncomputable def bumModel (lam a : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (ha : 0 < a) :
    TwoGroupsModel where
  π₀ := lam
  f₀ := betaPDFReal 1 1
  f₁ := betaPDFReal a 1
  π₀_nonneg := hlam₀
  π₀_le_one := hlam₁
  f₀_nonneg := betaPDFReal_nonneg one_pos one_pos
  f₁_nonneg := betaPDFReal_nonneg ha one_pos
  measurable_f₀ := measurable_betaPDFReal 1 1
  measurable_f₁ := measurable_betaPDFReal a 1
  integrable_f₀ := Integrable.of_integral_ne_zero (by
    rw [integral_betaPDFReal one_pos one_pos]
    exact one_ne_zero)
  integrable_f₁ := Integrable.of_integral_ne_zero (by
    rw [integral_betaPDFReal ha one_pos]
    exact one_ne_zero)
  integral_f₀ := integral_betaPDFReal one_pos one_pos
  integral_f₁ := integral_betaPDFReal ha one_pos

/-- **Adjusted log-likelihood-ratio score.** For a shape parameter `a` and a threshold `τ`,
`S(x) = (a - 1) (log x - log τ)` with Lean's `Real.log` (so `log 0 = 0`).

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2, Eq. (3)
(the adjusted log likelihood ratio score). -/
noncomputable def bumScore (a τ x : ℝ) : ℝ :=
  (a - 1) * (Real.log x - Real.log τ)

/-- **Beta(a, 1) density.** For `a > 0` and `0 < x < 1`, the `Beta(a, 1)` density is
`betaPDFReal a 1 x = a x^(a - 1)`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
B(a, b) density with its gamma-function constant, and the B(a, 1) signal density). -/
theorem betaPDFReal_shape_one {a x : ℝ} (ha : 0 < a) (hx₀ : 0 < x) (hx₁ : x < 1) :
    betaPDFReal a 1 x = a * x ^ (a - 1) := by
  have hb : 1 / beta a 1 = a := by
    rw [beta, Real.Gamma_one, Real.Gamma_add_one ha.ne']
    have := (Real.Gamma_pos_of_pos ha).ne'
    field_simp
  simp only [betaPDFReal, hx₀, hx₁, and_self, ↓reduceIte, hb, sub_self, Real.rpow_zero,
    mul_one]

private theorem betaPDFReal_one_one {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    betaPDFReal 1 1 x = 1 := by
  rw [betaPDFReal_shape_one one_pos hx₀ hx₁, sub_self, Real.rpow_zero, mul_one]

/-- **Mixture density of the two-groups form.** For `0 ≤ lam ≤ 1`, `0 < a` and `0 < x < 1`, the
mixture density of `bumModel lam a` at `x` is `bumDensity lam a x = lam + (1 - lam) a x^(a - 1)`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
distribution of the derived P-values as a mixture of the uniform and the B(a, 1) density). -/
theorem mixtureDensity_bumModel {lam a x : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (ha : 0 < a)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (bumModel lam a hlam₀ hlam₁ ha).mixtureDensity x = bumDensity lam a x := by
  simp only [TwoGroupsModel.mixtureDensity, bumModel, bumDensity,
    betaPDFReal_shape_one ha hx.1 hx.2, betaPDFReal_one_one hx.1 hx.2]
  ring

/-- **Laws of the two components.** For `0 ≤ lam ≤ 1` and `0 < a`, the null law of
`bumModel lam a` is the uniform law `Beta(1, 1)` and its non-null law is `Beta(a, 1)`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the noise
is B(1, 1) = uniform (0, 1) distributed and the signal is B(a, 1) distributed). -/
theorem bumModel_nullLaw_altLaw {lam a : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (ha : 0 < a) :
    (bumModel lam a hlam₀ hlam₁ ha).nullLaw = betaMeasure 1 1 ∧
      (bumModel lam a hlam₀ hlam₁ ha).altLaw = betaMeasure a 1 :=
  ⟨rfl, rfl⟩

/-- **The mixture density is positive.** For `0 < x`, `0 ≤ lam ≤ 1` and `0 < a`,
`0 < bumDensity lam a x`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
mixture density of the P-values). -/
theorem bumDensity_pos {lam a x : ℝ} (hx : 0 < x) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (ha : 0 < a) : 0 < bumDensity lam a x := by
  have hc : 0 < a * x ^ (a - 1) := mul_pos ha (Real.rpow_pos_of_pos hx _)
  unfold bumDensity
  rcases eq_or_lt_of_le hlam₀ with h | h
  · rw [← h, zero_add, sub_zero, one_mul]
    exact hc
  · have h1 : 0 ≤ 1 - lam := sub_nonneg.2 hlam₁
    have : 0 ≤ (1 - lam) * a * x ^ (a - 1) := by
      rw [mul_assoc]
      exact mul_nonneg h1 hc.le
    linarith

/-- **Distribution function of the mixture.** For `0 < a` and every real `x` (the model uses
`0 ≤ x ≤ 1`), `∫₀ˣ f(t | lam, a) dt = lam x + (1 - lam) x^a` with real powers.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
mixture of the uniform and the B(a, 1) density). -/
theorem integral_bumDensity (lam : ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, bumDensity lam a t = lam * x + (1 - lam) * x ^ a := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simp only [bumDensity]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero,
    sub_zero, smul_eq_mul]
  field_simp

/-- **A maximum-likelihood estimate has nonnegative log-likelihood.** For data `x` and a
maximum-likelihood estimate `(lam, a)` (`IsBUMMLE x lam a`), `0 ≤ bumLogLik lam a x`: the
parameters `lam = 1`, `a = 1/2` give the uniform density and log-likelihood `0`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
maximum-likelihood estimates) and Section 5 (all tests with random P-values as input gave a
fitted mixture parameter λ = 1). -/
theorem IsBUMMLE.nonneg_bumLogLik {m : ℕ} {x : Fin m → ℝ} {lam a : ℝ} (h : IsBUMMLE x lam a) :
    0 ≤ bumLogLik lam a x := by
  have h1 := h.2.2 1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  have h0 : bumLogLik 1 (1 / 2) x = 0 := by
    simp [bumLogLik, bumDensity]
  linarith

/-- **The score is the shifted log-likelihood ratio.** For `0 < a`, `0 < x` and `0 < τ`,
`S(x) = log (a x^(a - 1) / (a τ^(a - 1)))`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2, Eq. (3)
(the adjusted log likelihood ratio score). -/
theorem bumScore_eq_log_div {a τ x : ℝ} (ha : 0 < a) (hx : 0 < x) (hτ : 0 < τ) :
    bumScore a τ x = Real.log (a * x ^ (a - 1) / (a * τ ^ (a - 1))) := by
  have hxa : 0 < x ^ (a - 1) := Real.rpow_pos_of_pos hx _
  have hτa : 0 < τ ^ (a - 1) := Real.rpow_pos_of_pos hτ _
  rw [Real.log_div (mul_pos ha hxa).ne' (mul_pos ha hτa).ne', Real.log_mul ha.ne' hxa.ne',
    Real.log_mul ha.ne' hτa.ne', Real.log_rpow hx, Real.log_rpow hτ]
  unfold bumScore
  ring

/-- **The score as a difference of log density ratios.** For `0 < a` and `x, τ ∈ (0, 1)`,
`S(x)` is the log-likelihood ratio `log (f₁(x) / f₀(x))` of the `Beta(a, 1)` density `f₁` to the
uniform density `f₀` at `x`, minus the same ratio at `τ`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
unadjusted score with denominator the uniform density 1, and Eq. (3), adjusted and unadjusted
scores differing by an additive offset dependent on τ). -/
theorem bumScore_eq_llr_sub {a τ x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    bumScore a τ x = Real.log (betaPDFReal a 1 x / betaPDFReal 1 1 x) -
      Real.log (betaPDFReal a 1 τ / betaPDFReal 1 1 τ) := by
  rw [betaPDFReal_shape_one ha hx.1 hx.2, betaPDFReal_one_one hx.1 hx.2,
    betaPDFReal_shape_one ha hτ.1 hτ.2, betaPDFReal_one_one hτ.1 hτ.2, div_one, div_one,
    Real.log_mul ha.ne' (Real.rpow_pos_of_pos hx.1 _).ne',
    Real.log_mul ha.ne' (Real.rpow_pos_of_pos hτ.1 _).ne', Real.log_rpow hx.1,
    Real.log_rpow hτ.1]
  unfold bumScore
  ring

/-- **Positive scores mark P-values smaller than the threshold.** For `a < 1`, `0 < x` and `0 < τ`,
`0 < S(x)` iff `x < τ`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (after
Eq. (3): P-values smaller than the threshold τ score positively). -/
theorem bumScore_pos_iff {a τ x : ℝ} (ha : a < 1) (hx : 0 < x) (hτ : 0 < τ) :
    0 < bumScore a τ x ↔ x < τ := by
  have h : a - 1 < 0 := by linarith
  unfold bumScore
  rw [← Real.log_lt_log_iff hx hτ]
  constructor
  · intro hp
    by_contra hc
    push Not at hc
    nlinarith
  · intro hl
    nlinarith

/-- **Negative scores mark P-values larger than the threshold.** For `a < 1`, `0 < x` and `0 < τ`,
`S(x) < 0` iff `τ < x`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (after
Eq. (3): P-values larger than the threshold τ are assigned negative scores). -/
theorem bumScore_neg_iff {a τ x : ℝ} (ha : a < 1) (hx : 0 < x) (hτ : 0 < τ) :
    bumScore a τ x < 0 ↔ τ < x := by
  have h : a - 1 < 0 := by linarith
  unfold bumScore
  rw [← Real.log_lt_log_iff hτ hx]
  constructor
  · intro hp
    by_contra hc
    push Not at hc
    nlinarith
  · intro hl
    nlinarith

/-- **The signal density tends to the uniform density as `a → 1`.** For `x ∈ (0, 1)`, the
`Beta(a, 1)` density `betaPDFReal a 1 x` tends to the uniform density `betaPDFReal 1 1 x` as
`a → 1`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (for
a → 1 the density of the signal component converges to that of the background model). -/
theorem tendsto_betaPDFReal_shape_nhds_one {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun a => betaPDFReal a 1 x) (𝓝 1) (𝓝 (betaPDFReal 1 1 x)) := by
  rw [betaPDFReal_one_one hx.1 hx.2]
  have hev : (fun a : ℝ => a * x ^ (a - 1)) =ᶠ[𝓝 1] fun a => betaPDFReal a 1 x := by
    filter_upwards [lt_mem_nhds one_pos] with a ha
    exact (betaPDFReal_shape_one ha hx.1 hx.2).symm
  refine Tendsto.congr' hev ?_
  have hc : ContinuousAt (fun a : ℝ => a * x ^ (a - 1)) 1 :=
    continuousAt_id.mul
      (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const) (Or.inl hx.1.ne'))
  simpa using hc.tendsto

/-- **The score tends to zero as `a → 1`.** For every threshold `τ` and every `x`,
`S(x) = (a - 1)(log x - log τ) → 0` as `a → 1`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (for
a → 1 the score converges to 0 for all x). -/
theorem tendsto_bumScore_nhds_one (τ x : ℝ) :
    Tendsto (fun a => bumScore a τ x) (𝓝 1) (𝓝 0) := by
  have hc : Continuous fun a : ℝ => (a - 1) * (Real.log x - Real.log τ) := by fun_prop
  simpa [bumScore] using hc.tendsto 1

/-- **The score tends to `-∞` as `τ → 0⁺`.** For `a < 1` and every `x`, `S(x) → -∞` as the
threshold `τ` decreases to `0`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (after
Eq. (3): for τ → 0 the score S(x) → −∞). -/
theorem tendsto_bumScore_nhdsGT_zero {a : ℝ} (ha : a < 1) (x : ℝ) :
    Tendsto (fun τ => bumScore a τ x) (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun τ => (1 - a) * Real.log τ) (𝓝[>] 0) atBot :=
    Tendsto.const_mul_atBot (by linarith) Real.tendsto_log_nhdsGT_zero
  rw [tendsto_atBot]
  intro b
  filter_upwards [tendsto_atBot.1 h1 (b - (a - 1) * Real.log x)] with τ hτ
  unfold bumScore
  linarith

/-- **All scores become positive as `τ → 1`.** For `a < 1` and `x ∈ (0, 1)`, `0 < S(x)` for
every threshold `τ` close enough to `1`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (after
Eq. (3): for τ → 1 all scores will be positive). -/
theorem eventually_bumScore_pos_nhds_one {a x : ℝ} (ha : a < 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ τ in 𝓝 1, 0 < bumScore a τ x := by
  filter_upwards [lt_mem_nhds hx.2] with τ hτ
  exact (bumScore_pos_iff ha hx.1 (hx.1.trans hτ)).2 hτ

/-- **Expected score under the uniform law.** For every shape parameter `a` and threshold `τ`,
`∫₀¹ S(x) dx = (1 - a)(1 + log τ)`, the expected score of a uniform P-value.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (under the
null hypothesis the P-values are uniform and the expected subnetwork score scales linearly with
its size). -/
theorem integral_bumScore (a τ : ℝ) :
    ∫ x in (0 : ℝ)..1, bumScore a τ x = (1 - a) * (1 + Real.log τ) := by
  simp only [bumScore]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_log'
      intervalIntegrable_const, integral_log, intervalIntegral.integral_const]
  simp only [Real.log_one, mul_zero, zero_mul, sub_zero, smul_eq_mul, one_mul]
  ring

/-- **When the expected score is negative.** For `a < 1` and `0 < τ`, the expected score
`∫₀¹ S(x) dx` of a uniform P-value is negative iff `τ < e⁻¹`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (an
appropriate choice of the FDR ensures a negative subnet score, which guarantees locality). -/
theorem integral_bumScore_neg_iff {a τ : ℝ} (ha : a < 1) (hτ : 0 < τ) :
    (∫ x in (0 : ℝ)..1, bumScore a τ x) < 0 ↔ τ < Real.exp (-1) := by
  have h : 0 < 1 - a := by linarith
  rw [integral_bumScore, ← Real.log_lt_log_iff hτ (Real.exp_pos _), Real.log_exp]
  constructor
  · intro hp
    by_contra hc
    push Not at hc
    nlinarith
  · intro hl
    nlinarith

end MathlibExt.Probability.Statistics.BetaUniformMixture
