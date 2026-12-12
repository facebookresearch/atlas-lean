/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Sample-overlap bias in two-sample Mendelian randomization

In a two-sample Mendelian randomization analysis with `K` uncorrelated genetic instruments, the
instrument–exposure associations are estimated in a sample of size `N_X`, the instrument–outcome
associations in a sample of size `N_Y`, and `n` participants belong to both samples. The
causal estimate is the inverse-variance-weighted (IVW) estimate.

## Main results

* `firstOrderBias_eq`: in the summary-statistic model whose errors are described by
  `OverlapErrors`, the **first-order bias** (the bias of the ratio of the expected IVW numerator
  and the expected IVW denominator) is `(s σ_XY / σ_X² − β) / E(F)`, with the overlap fraction
  `s = n / N_Y` and the F parameter `E(F) = 1 + N_X ∑ⱼ Vⱼ αⱼ² / (K σ_X²)`: it is affine in the
  overlap fraction.
* `firstOrderBias_one_sample`: with a single sample and under the causal null it is
  `σ_XY / (σ_X² E(F))` (equation (1) of the source).
* `firstOrderBias_disjoint`, `firstOrderEstimate_disjoint`: with disjoint samples it is `−β / E(F)`,
  zero under the null, and the first-order estimate `β (1 − 1 / E(F))` lies between `0` and `β`
  (of either sign): any bias is toward the null.
* `firstOrderBias_null_eq_ols`: under the causal null it is `β_OLS · s / E(F)` divided by `1 − R²`
  (equation (3) of the source has no factor `1 / (1 − R²)`, which is close to `1` for weak
  instruments); `firstOrderBias_null_eq_relativeBias` writes it as `σ_XY / σ_X²` times
  `relativeBias`, which gives the `10%`, `5%` and `3%` of the source for `E(F) = 10`.
* `typeOneError_eq`: if the estimate has the Gaussian law with mean `bias` and variance `se²`, the
  two-sided Wald test of size `5%` rejects with probability
  `2 - Φ(1.96 - bias / se) - Φ(1.96 + bias / se)` (equation (4)).
* `fStatistic` (equation (6)) and `ivVariance_eq` (equation (5)).

## Modelling choices

* The source obtains its bias formulas by theory and simulation: the first-order bias of the
  one-sample two-stage least squares estimate (Nagar; Bun and Windmeijer), and a bilinearity
  argument for the covariance of the first- and second-stage errors that is linear in the shared
  participants. Here the first-order bias is the ratio of the expectations of the numerator and the
  denominator of the IVW estimate, whose numerator expectation is exactly linear in the number of
  shared participants. The expectation of the ratio itself is not claimed: for a single
  instrument it is undefined, and for `K` instruments the Nagar bias has `K - 2` in place of `K`.
* The errors of the association estimates are described by their first and second moments:
  the association of instrument `j` with the exposure is `α_j + e_j` and with the outcome
  `β α_j + f_j`, where `e_j`, `f_j` have mean zero, `Var e_j = σ_X² / (N_X V_j)` and
  `Cov (e_j, f_j) = n σ_XY / (N_X N_Y V_j)` (for the regression of the exposure on the standardized
  genotype of variance `V_j` in samples of sizes `N_X`, `N_Y` with `n` shared participants whose
  errors have covariance `σ_XY`). The IVW weights are the inverse variances of the outcome
  associations, proportional to `V_j`.
* The overlap fraction is `s = n / N_Y`, the number of shared participants over the size of the
  outcome sample. The source (and the page) measures `s` relative to the larger of the two samples;
  the two agree when `N_Y ≥ N_X`, in particular for the equal sample sizes of its simulations, but
  for `N_X > N_Y` the first-order fraction is `n / N_Y`, not `n / N_X`: only the shared participants
  correlate the errors, and the correlation is scaled by the outcome sample. This is a correction of
  the source derived here (the example `N_X = 10 000 ⊃ N_Y = 1 000` is full overlap to first order).
* The page's relative bias (the IV bias over the OLS bias) is `s / ((1 − R²) E(F))` to first
  order (`firstOrderBias_null_eq_ols`), and `s / E(F)` up to the factor `1 − R²`; `relativeBias`
  is the quantity `s / E(F)` of the source's `10%`, `5%`, `3%`
  (`firstOrderBias_null_eq_relativeBias`).

## References

* S. Burgess, N. M. Davies and S. G. Thompson, *Bias due to participant overlap in two-sample
  Mendelian randomization*, Genetic Epidemiology 40 (2016), 597–608,
  <https://doi.org/10.1002/gepi.21998> (PMC5082560): Section 2, equations (1) and (3)–(6), and
  Section 3; read in the published (open access) version.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.SampleOverlapBias

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### The standard normal law and the Type 1 error rate -/

/-- The standard normal distribution function `Φ`. -/
noncomputable def stdNormalCdf (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- The standard normal law is invariant under `t ↦ -t`. -/
theorem stdNormal_map_neg : (gaussianReal 0 1).map (fun t => -t) = gaussianReal 0 1 := by
  simpa using gaussianReal_map_neg (μ := 0) (v := 1)

/-- The standard normal law has no atoms. -/
instance : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero

theorem stdNormalCdf_eq_real (x : ℝ) : stdNormalCdf x = (gaussianReal 0 1).real (Iic x) :=
  cdf_eq_real _ x

/-- Symmetry of the standard normal distribution function: `Φ(-x) = 1 - Φ(x)`. -/
theorem stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x := by
  have h1 : (gaussianReal 0 1) (Iic (-x)) = (gaussianReal 0 1) (Ici x) := by
    calc (gaussianReal 0 1) (Iic (-x))
        = ((gaussianReal 0 1).map fun t => -t) (Iic (-x)) := by rw [stdNormal_map_neg]
      _ = (gaussianReal 0 1) ((fun t : ℝ => -t) ⁻¹' Iic (-x)) :=
          Measure.map_apply measurable_neg measurableSet_Iic
      _ = (gaussianReal 0 1) (Ici x) := by
          congr 1; ext t; simp
  have h2 : (gaussianReal 0 1).real (Ici x) = 1 - (gaussianReal 0 1).real (Iic x) := by
    have : Ici x = (Iio x)ᶜ := by ext t; simp
    rw [this, probReal_compl_eq_one_sub measurableSet_Iio]
    congr 1
    exact measureReal_congr Iio_ae_eq_Iic
  rw [stdNormalCdf_eq_real, stdNormalCdf_eq_real, ← h2, measureReal_def, measureReal_def, h1]

/-- The probability that a Gaussian variable with mean `δ` and variance `1` exceeds `c ≥ 0` in
absolute value is `2 - Φ(c - δ) - Φ(c + δ)`. -/
theorem gaussian_two_sided_tail {c : ℝ} (hc : 0 ≤ c) (δ : ℝ) :
    (gaussianReal δ 1).real {t | c < |t|} = 2 - stdNormalCdf (c - δ) - stdNormalCdf (c + δ) := by
  have hδ : gaussianReal δ 1 = (gaussianReal 0 1).map (· + δ) := by
    rw [gaussianReal_map_add_const, zero_add]
  have hreal : ∀ B : Set ℝ, MeasurableSet B →
      (gaussianReal δ 1).real B = (gaussianReal 0 1).real ((· + δ) ⁻¹' B) := by
    intro B hB
    rw [measureReal_def, measureReal_def, hδ, Measure.map_apply (by fun_prop) hB]
  have hS : {t : ℝ | c < |t|} = Ioi c ∪ Iio (-c) := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio]
    constructor
    · intro h
      rcases le_total 0 t with ht | ht
      · left; rwa [abs_of_nonneg ht] at h
      · right; rw [abs_of_nonpos ht] at h; linarith
    · rintro (h | h)
      · exact lt_of_lt_of_le h (le_abs_self t)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
  have hdisj : Disjoint (Ioi c) (Iio (-c)) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    simp only [mem_Ioi, mem_Iio] at h1 h2
    linarith
  rw [hS, measureReal_union hdisj measurableSet_Iio, hreal _ measurableSet_Ioi,
    hreal _ measurableSet_Iio]
  have e1 : (· + δ) ⁻¹' Ioi c = Ioi (c - δ) := by ext t; simp [sub_lt_iff_lt_add]
  have e2 : (· + δ) ⁻¹' Iio (-c) = Iio (-c - δ) := by ext t; simp [lt_sub_iff_add_lt]
  have e3 : (gaussianReal 0 1).real (Ioi (c - δ)) = 1 - stdNormalCdf (c - δ) := by
    rw [stdNormalCdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  have e4 : (gaussianReal 0 1).real (Iio (-c - δ)) = stdNormalCdf (-c - δ) := by
    rw [stdNormalCdf_eq_real]
    exact measureReal_congr Iio_ae_eq_Iic
  have e5 : stdNormalCdf (-c - δ) = 1 - stdNormalCdf (c + δ) := by
    rw [← stdNormalCdf_neg]; congr 1; ring
  rw [e1, e2, e3, e4, e5]
  ring


/-- The **approximate Type 1 error rate** of the two-sided Wald test of size `5%` of an estimate
with the given `bias` and standard error `se`:
`2 - Φ(1.96 - bias / se) - Φ(1.96 + bias / se)` (equation (4)). -/
noncomputable def typeOneError (bias se : ℝ) : ℝ :=
  2 - stdNormalCdf (1.96 - bias / se) - stdNormalCdf (1.96 + bias / se)

/-- **The Type 1 error rate of the Wald test** (equation (4)): an estimate with the Gaussian law of
mean `bias` and variance `se²` rejects the null `β = 0` at the `5%` level, that is satisfies
`|estimate / se| > 1.96`, with probability `typeOneError bias se`.

Source: Burgess, Davies and Thompson (2016), equation (4); the Gaussian computation is derived
here. -/
theorem typeOneError_eq (bias : ℝ) {se : ℝ} (hse : 0 < se) :
    (gaussianReal bias (NNReal.mk (se ^ 2) (sq_nonneg se))).real {b | 1.96 < |b / se|} =
      typeOneError bias se := by
  have hv : NNReal.mk (se ^ 2) (sq_nonneg se) ≠ 0 := by
    intro h
    have h' : se ^ 2 = 0 := by
      have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
      simpa using this
    exact hse.ne' (pow_eq_zero_iff (two_ne_zero) |>.mp h')
  have hmap := gaussianReal_map_div_const (μ := bias) (v := NNReal.mk (se ^ 2) (sq_nonneg se)) se
  have hv1 : NNReal.mk (se ^ 2) (sq_nonneg se) / NNReal.mk (se ^ 2) (sq_nonneg se) = 1 :=
    div_self hv
  rw [hv1] at hmap
  have hmeas : MeasurableSet {t : ℝ | 1.96 < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have : (gaussianReal bias (NNReal.mk (se ^ 2) (sq_nonneg se))).real {b | 1.96 < |b / se|} =
      (gaussianReal (bias / se) 1).real {t | 1.96 < |t|} := by
    rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) hmeas]
    rfl
  rw [this, gaussian_two_sided_tail (by norm_num) (bias / se)]
  rfl

/-! ### The F statistic, the variance of the IV estimate -/

/-- The **F statistic** of the regression of the risk factor on `K` instruments in a sample of size
`N` with proportion of explained variance `R²` (equation (6)). -/
noncomputable def fStatistic (N K : ℕ) (R2 : ℝ) : ℝ :=
  ((N : ℝ) - K - 1) / K * (R2 / (1 - R2))

/-- The F statistic is strictly increasing in `R²` on `[0, 1)`. -/
theorem fStatistic_strictMonoOn {N K : ℕ} (hK : 0 < K) (hN : K + 1 < N) :
    StrictMonoOn (fStatistic N K) (Ico 0 1) := by
  intro a ha b hb hab
  have hc : 0 < ((N : ℝ) - K - 1) / K := by
    have : (K : ℝ) + 1 < N := by exact_mod_cast hN
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    exact div_pos (by linarith) hK'
  unfold fStatistic
  refine mul_lt_mul_of_pos_left ?_ hc
  have h1 : 0 < 1 - b := by linarith [hb.2]
  have h2 : 0 < 1 - a := by linarith [ha.2]
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

/-- The **standard asymptotic variance** `Var(g) Var(R_Y) / Cov(g, X)²` of the IV (ratio) estimate
with an instrument `g`, exposure `X` and residual outcome `R_Y` (not derived here: only the identity
below is proved) is `Var(R_Y) / (Var(X) ρ²)` with
`ρ² = Cov(g, X)² / (Var(g) Var(X))` the squared correlation of the instrument and the exposure
(equation (5), per observation). -/
theorem ivVariance_eq {varG varX varRY covGX : ℝ} (hG : 0 < varG) (hX : 0 < varX)
    (hc : covGX ≠ 0) :
    varG * varRY / covGX ^ 2 = varRY / (varX * (covGX ^ 2 / (varG * varX))) := by
  field_simp


/-! ### The first-order bias of the IVW estimate with overlapping samples -/

/-- The setting of a two-sample analysis with `K` uncorrelated instruments: `α j` the per-allele
effect of instrument `j` on the exposure, `V j > 0` its genotype variance, `σX2 > 0` the variance of
the first-stage error, `σXY` the covariance of the first- and second-stage errors, `NX`, `NY` the
sizes of the exposure and the outcome samples and `n` the number of participants in both. -/
structure OverlapSetting (K : ℕ) where
  /-- The effect of each instrument on the exposure. -/
  α : Fin K → ℝ
  /-- The variance of each instrument. -/
  V : Fin K → ℝ
  /-- The variance of the first-stage error. -/
  σX2 : ℝ
  /-- The covariance of the first- and second-stage errors. -/
  σXY : ℝ
  /-- The size of the exposure sample. -/
  NX : ℝ
  /-- The size of the outcome sample. -/
  NY : ℝ
  /-- The number of participants in both samples. -/
  n : ℝ
  /-- The instruments have positive variances. -/
  V_pos : ∀ j, 0 < V j
  /-- The first-stage error variance is positive. -/
  σX2_pos : 0 < σX2
  /-- The exposure sample is nonempty. -/
  NX_pos : 0 < NX
  /-- The outcome sample is nonempty. -/
  NY_pos : 0 < NY

namespace OverlapSetting

variable {K : ℕ} (S : OverlapSetting K)

/-- The **overlap fraction** `s = n / N_Y`, relative to the outcome sample: the first-order fraction
whatever the sizes of the samples. The source measures it relative to the larger of the two samples,
which agrees when `N_Y ≥ N_X` and differs when `N_X > N_Y`; this correction is derived here. -/
noncomputable def overlap : ℝ := S.n / S.NY

/-- The variance `∑ⱼ Vⱼ αⱼ²` of the genetic part of the exposure. -/
noncomputable def geneticVariance : ℝ := ∑ j, S.V j * S.α j ^ 2

/-- The **F parameter** `E(F) = 1 + N_X ∑ⱼ Vⱼ αⱼ² / (K σ_X²) = 1 + μ / K`, where
`μ = N_X ∑ⱼ Vⱼ αⱼ² / σ_X²` is the concentration parameter. -/
noncomputable def fParam : ℝ := 1 + S.NX * S.geneticVariance / (K * S.σX2)

/-- The proportion `R² = ∑ⱼ Vⱼ αⱼ² / (∑ⱼ Vⱼ αⱼ² + σ_X²)` of the variance of the exposure explained
by the instruments. -/
noncomputable def rSquared : ℝ := S.geneticVariance / (S.geneticVariance + S.σX2)

/-- The observational (OLS) regression coefficient of the outcome on the exposure under the causal
null: the covariance of the exposure and the outcome, `σ_XY`, over the variance of the exposure. -/
noncomputable def olsNull : ℝ := S.σXY / (S.geneticVariance + S.σX2)

theorem geneticVariance_nonneg : 0 ≤ S.geneticVariance :=
  Finset.sum_nonneg fun j _ => mul_nonneg (S.V_pos j).le (sq_nonneg _)

theorem fParam_eq_rSquared (hK : 0 < K) :
    S.fParam = 1 + S.NX / K * (S.rSquared / (1 - S.rSquared)) := by
  have hA := S.geneticVariance_nonneg
  have h1 : 0 < S.geneticVariance + S.σX2 := by linarith [S.σX2_pos]
  have h2 : 1 - S.rSquared = S.σX2 / (S.geneticVariance + S.σX2) := by
    unfold rSquared; field_simp; ring
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  rw [h2]
  unfold fParam rSquared
  field_simp

theorem one_le_fParam : 1 ≤ S.fParam := by
  unfold fParam
  have hA := S.geneticVariance_nonneg
  have : 0 ≤ S.NX * S.geneticVariance / (K * S.σX2) := by
    have := S.NX_pos; have := S.σX2_pos
    positivity
  linarith

end OverlapSetting

variable {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The errors `e j`, `f j` of the associations of instrument `j` with the exposure and with the
outcome, in the setting `S`: they have mean zero, `Var e_j = σ_X² / (N_X V_j)`, and
`Cov (e_j, f_j) = n σ_XY / (N_X N_Y V_j)`, the covariance of the regression coefficients in two
samples that share `n` participants whose errors have covariance `σ_XY`, which is linear in the
number of shared participants. -/
structure OverlapErrors (S : OverlapSetting K) (P : Measure Ω) (e f : Fin K → Ω → ℝ) : Prop where
  /-- The exposure association errors are integrable. -/
  integrable_e : ∀ j, Integrable (e j) P
  /-- The outcome association errors are integrable. -/
  integrable_f : ∀ j, Integrable (f j) P
  /-- The squared exposure association errors are integrable. -/
  integrable_ee : ∀ j, Integrable (fun w => e j w ^ 2) P
  /-- The products of the errors are integrable. -/
  integrable_ef : ∀ j, Integrable (fun w => e j w * f j w) P
  /-- The exposure association errors have mean zero. -/
  mean_e : ∀ j, ∫ w, e j w ∂P = 0
  /-- The outcome association errors have mean zero. -/
  mean_f : ∀ j, ∫ w, f j w ∂P = 0
  /-- The variance of the exposure association error. -/
  second_e : ∀ j, ∫ w, e j w ^ 2 ∂P = S.σX2 / (S.NX * S.V j)
  /-- The covariance of the exposure and outcome association errors. -/
  cross_ef : ∀ j, ∫ w, e j w * f j w ∂P = S.n * S.σXY / (S.NX * S.NY * S.V j)

/-- The numerator `∑ⱼ Vⱼ β̂_{Xj} β̂_{Yj}` of the IVW estimate, with the weights `Vⱼ`, proportional
to the inverse variances of the outcome associations `β̂_{Yj} = β αⱼ + fⱼ` (the exposure
associations are `β̂_{Xj} = αⱼ + eⱼ`), for the causal effect `β`. -/
noncomputable def ivwNumerator (S : OverlapSetting K) (β : ℝ) (e f : Fin K → Ω → ℝ) (w : Ω) : ℝ :=
  ∑ j, S.V j * ((S.α j + e j w) * (β * S.α j + f j w))

/-- The denominator `∑ⱼ Vⱼ β̂_{Xj}²` of the IVW estimate. -/
noncomputable def ivwDenominator (S : OverlapSetting K) (e : Fin K → Ω → ℝ) (w : Ω) : ℝ :=
  ∑ j, S.V j * (S.α j + e j w) ^ 2

section Moments

variable {S : OverlapSetting K} {P : Measure Ω} {e f : Fin K → Ω → ℝ}

/-- The expectation of the IVW numerator, derived here: it is linear in the number `n` of shared
participants. -/
theorem integral_ivwNumerator [IsProbabilityMeasure P] (h : OverlapErrors S P e f) (β : ℝ) :
    ∫ w, ivwNumerator S β e f w ∂P =
      β * S.geneticVariance + K * (S.n * S.σXY / (S.NX * S.NY)) := by
  have hterm : ∀ j, ∫ w, S.V j * ((S.α j + e j w) * (β * S.α j + f j w)) ∂P =
      S.V j * (β * S.α j ^ 2) + S.n * S.σXY / (S.NX * S.NY) := by
    intro j
    have hexp : (fun w => S.V j * ((S.α j + e j w) * (β * S.α j + f j w))) =
        fun w => S.V j * (β * S.α j ^ 2) + (S.V j * S.α j) * f j w +
          (S.V j * (β * S.α j)) * e j w + S.V j * (e j w * f j w) := by
      funext w; ring
    have i0 : Integrable (fun _ : Ω => S.V j * (β * S.α j ^ 2)) P := integrable_const _
    have i1 : Integrable (fun w => (S.V j * S.α j) * f j w) P :=
      (h.integrable_f j).const_mul _
    have i2 : Integrable (fun w => (S.V j * (β * S.α j)) * e j w) P :=
      (h.integrable_e j).const_mul _
    have i3 : Integrable (fun w => S.V j * (e j w * f j w)) P :=
      (h.integrable_ef j).const_mul _
    have a1 := integral_add (μ := P)
      (f := fun w => S.V j * (β * S.α j ^ 2) + (S.V j * S.α j) * f j w +
        (S.V j * (β * S.α j)) * e j w) (g := fun w => S.V j * (e j w * f j w))
      ((i0.add i1).add i2) i3
    have a2 := integral_add (μ := P)
      (f := fun w => S.V j * (β * S.α j ^ 2) + (S.V j * S.α j) * f j w)
      (g := fun w => (S.V j * (β * S.α j)) * e j w) (i0.add i1) i2
    have a3 := integral_add (μ := P) (f := fun _ : Ω => S.V j * (β * S.α j ^ 2))
      (g := fun w => (S.V j * S.α j) * f j w) i0 i1
    rw [hexp, a1, a2, a3, integral_const, integral_const_mul, integral_const_mul,
      integral_const_mul, h.mean_f j, h.mean_e j, h.cross_ef j]
    have hV := (S.V_pos j).ne'
    simp only [probReal_univ, smul_eq_mul, mul_zero, add_zero, one_mul]
    field_simp
  have hint : ∀ j ∈ Finset.univ, Integrable
      (fun w => S.V j * ((S.α j + e j w) * (β * S.α j + f j w))) P := by
    intro j _
    have hexp : (fun w => S.V j * ((S.α j + e j w) * (β * S.α j + f j w))) =
        fun w => S.V j * (β * S.α j ^ 2) + (S.V j * S.α j) * f j w +
          (S.V j * (β * S.α j)) * e j w + S.V j * (e j w * f j w) := by
      funext w; ring
    rw [hexp]
    exact (((integrable_const _).add ((h.integrable_f j).const_mul _)).add
      ((h.integrable_e j).const_mul _)).add ((h.integrable_ef j).const_mul _)
  unfold ivwNumerator
  rw [integral_finsetSum _ hint]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold OverlapSetting.geneticVariance
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- The expectation of the IVW denominator, derived here. -/
theorem integral_ivwDenominator [IsProbabilityMeasure P] (h : OverlapErrors S P e f) :
    ∫ w, ivwDenominator S e w ∂P = S.geneticVariance + K * (S.σX2 / S.NX) := by
  have hexp : ∀ j, (fun w => S.V j * (S.α j + e j w) ^ 2) =
      fun w => S.V j * S.α j ^ 2 + (2 * S.V j * S.α j) * e j w + S.V j * e j w ^ 2 := by
    intro j; funext w; ring
  have hint : ∀ j ∈ Finset.univ, Integrable (fun w => S.V j * (S.α j + e j w) ^ 2) P := by
    intro j _
    rw [hexp j]
    exact ((integrable_const _).add ((h.integrable_e j).const_mul _)).add
      ((h.integrable_ee j).const_mul _)
  have hterm : ∀ j, ∫ w, S.V j * (S.α j + e j w) ^ 2 ∂P =
      S.V j * S.α j ^ 2 + S.σX2 / S.NX := by
    intro j
    have i0 : Integrable (fun _ : Ω => S.V j * S.α j ^ 2) P := integrable_const _
    have i1 : Integrable (fun w => (2 * S.V j * S.α j) * e j w) P :=
      (h.integrable_e j).const_mul _
    have i2 : Integrable (fun w => S.V j * e j w ^ 2) P := (h.integrable_ee j).const_mul _
    have a1 := integral_add (μ := P)
      (f := fun w => S.V j * S.α j ^ 2 + (2 * S.V j * S.α j) * e j w)
      (g := fun w => S.V j * e j w ^ 2) (i0.add i1) i2
    have a2 := integral_add (μ := P) (f := fun _ : Ω => S.V j * S.α j ^ 2)
      (g := fun w => (2 * S.V j * S.α j) * e j w) i0 i1
    rw [hexp j, a1, a2, integral_const, integral_const_mul, integral_const_mul, h.mean_e j,
      h.second_e j]
    have hV := (S.V_pos j).ne'
    have hNX := S.NX_pos.ne'
    simp only [probReal_univ, smul_eq_mul, mul_zero, add_zero]
    field_simp
  unfold ivwDenominator
  rw [integral_finsetSum _ hint]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rfl

end Moments

/-- The **first-order IVW estimate**: the ratio of the expected IVW numerator and the expected IVW
denominator. -/
noncomputable def firstOrderEstimate (S : OverlapSetting K) (P : Measure Ω) (β : ℝ)
    (e f : Fin K → Ω → ℝ) : ℝ :=
  (∫ w, ivwNumerator S β e f w ∂P) / ∫ w, ivwDenominator S e w ∂P

/-- The **first-order bias** of the IVW estimate: the first-order IVW estimate minus the causal
effect `β`. -/
noncomputable def firstOrderBias (S : OverlapSetting K) (P : Measure Ω) (β : ℝ)
    (e f : Fin K → Ω → ℝ) : ℝ :=
  firstOrderEstimate S P β e f - β

/-- **The first-order bias of the IVW estimate with overlapping samples**, derived here: with
`K ≥ 1` instruments,
`firstOrderBias = (s σ_XY / σ_X² − β) / E(F)` with the overlap fraction `s = n / N_Y`: the bias is
affine in the overlap fraction, equal to `−β / E(F)` (in the direction of the null) without overlap
and with the slope `σ_XY / (σ_X² E(F))` in the overlap fraction. For `N_X > N_Y` the fraction is
`n / N_Y`, not the source's `n / max (N_X, N_Y)`: a correction derived here (only the shared
participants correlate the errors, and the correlation is scaled by the outcome sample).

Source: Burgess, Davies and Thompson (2016), Section 2.4, equation (1) for `s = 1` and the
covariance argument of the paragraph that follows it. -/
theorem firstOrderBias_eq {S : OverlapSetting K} {P : Measure Ω} [IsProbabilityMeasure P]
    {e f : Fin K → Ω → ℝ} (hK : 0 < K) (h : OverlapErrors S P e f) (β : ℝ) :
    firstOrderBias S P β e f = (S.overlap * S.σXY / S.σX2 - β) / S.fParam := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hNX := S.NX_pos
  have hNY := S.NY_pos
  have hσ := S.σX2_pos
  have hF : 0 < S.fParam := by linarith [S.one_le_fParam]
  have hden : S.geneticVariance + K * (S.σX2 / S.NX) = K * (S.σX2 / S.NX) * S.fParam := by
    unfold OverlapSetting.fParam
    field_simp
    ring
  have hD : 0 < K * (S.σX2 / S.NX) * S.fParam := by positivity
  unfold firstOrderBias firstOrderEstimate
  rw [integral_ivwNumerator h β, integral_ivwDenominator h, hden]
  unfold OverlapSetting.overlap
  have hv : S.σX2 / S.NX ≠ 0 := by positivity
  have hq : (K : ℝ) * (S.n * S.σXY / (S.NX * S.NY)) =
      K * (S.σX2 / S.NX) * (S.n / S.NY * S.σXY / S.σX2) := by
    field_simp
  have hnum : β * S.geneticVariance + K * (S.n * S.σXY / (S.NX * S.NY)) -
      K * (S.σX2 / S.NX) * S.fParam * β =
      K * (S.σX2 / S.NX) * (S.n / S.NY * S.σXY / S.σX2 - β) := by
    linear_combination β * hden + hq
  rw [div_sub' hD.ne', hnum]
  field_simp


/-- The **relative bias** `s / E(F)`, the first-order bias under the null in units of `σ_XY / σ_X²`
(`firstOrderBias_null_eq_relativeBias`), for the overlap fraction `s`. For `E(F) = 10`, it is `10%`
with full overlap, `5%` with half overlap and `3%` with `30%` overlap, the figures of the source,
which the source states relative to the OLS bias; the exact first-order figure relative to the OLS
bias has the extra factor `1 / (1 − R²)` (`firstOrderBias_null_eq_ols`). -/
noncomputable def relativeBias (s fParam : ℝ) : ℝ := s / fParam

section Corollaries

variable {S : OverlapSetting K} {P : Measure Ω} [IsProbabilityMeasure P] {e f : Fin K → Ω → ℝ}

/-- **Disjoint samples**: the first-order bias is `−β / E(F)`: in the direction of the null, and
zero under the null.

Source: Burgess, Davies and Thompson (2016), Section 2.1 (any bias with two non-overlapping
samples is in the direction of the null) and the introduction; derived here. -/
theorem firstOrderBias_disjoint (hK : 0 < K) (h : OverlapErrors S P e f) (hn : S.n = 0) (β : ℝ) :
    firstOrderBias S P β e f = -β / S.fParam := by
  rw [firstOrderBias_eq hK h]
  simp [OverlapSetting.overlap, hn]

/-- With disjoint samples the first-order IVW estimate is `β (1 − 1 / E(F))`. -/
theorem firstOrderEstimate_disjoint_eq (hK : 0 < K) (h : OverlapErrors S P e f) (hn : S.n = 0)
    (β : ℝ) : firstOrderEstimate S P β e f = β * (1 - 1 / S.fParam) := by
  have hb := firstOrderBias_disjoint hK h hn β
  unfold firstOrderBias at hb
  have hF : 1 ≤ S.fParam := S.one_le_fParam
  have hF0 : 0 < S.fParam := by linarith
  have : firstOrderEstimate S P β e f = β + -β / S.fParam := by linarith
  rw [this]; field_simp; ring

/-- With disjoint samples the first-order estimate lies between `0` and `β` for every causal
effect `β` (of either sign): the bias is toward the null, as with a regression dilution. -/
theorem firstOrderEstimate_disjoint (hK : 0 < K) (h : OverlapErrors S P e f) (hn : S.n = 0)
    (β : ℝ) :
    (0 ≤ β → 0 ≤ firstOrderEstimate S P β e f ∧ firstOrderEstimate S P β e f ≤ β) ∧
      (β ≤ 0 → β ≤ firstOrderEstimate S P β e f ∧ firstOrderEstimate S P β e f ≤ 0) := by
  rw [firstOrderEstimate_disjoint_eq hK h hn]
  have hF : 1 ≤ S.fParam := S.one_le_fParam
  have hF0 : 0 < S.fParam := by linarith
  have h1 : 1 / S.fParam ≤ 1 := by rw [div_le_one hF0]; exact hF
  have h2 : 0 ≤ 1 / S.fParam := by positivity
  refine ⟨fun hβ => ⟨mul_nonneg hβ (by linarith), by nlinarith⟩, fun hβ => ⟨by nlinarith, ?_⟩⟩
  exact mul_nonpos_of_nonpos_of_nonneg hβ (by linarith)

/-- **One sample** (`n = N_Y`) under the causal null: the first-order bias is
`σ_XY / (σ_X² E(F))`.

Source: Burgess, Davies and Thompson (2016), equation (1). -/
theorem firstOrderBias_one_sample (hK : 0 < K) (h : OverlapErrors S P e f) (hn : S.n = S.NY) :
    firstOrderBias S P 0 e f = S.σXY / (S.σX2 * S.fParam) := by
  rw [firstOrderBias_eq hK h]
  have := S.NY_pos.ne'
  have := S.σX2_pos.ne'
  have hF : S.fParam ≠ 0 := by linarith [S.one_le_fParam]
  simp only [OverlapSetting.overlap, hn, sub_zero]
  field_simp

/-- **Partial overlap under the causal null** (equation (3) of the source, with the exact
factor): the first-order bias is the observational estimate times the overlap fraction times
`1 / E(F)`, divided by `1 − R²`, which is close to `1` for weak instruments:
`firstOrderBias = (β_OLS · s / E(F)) / (1 − R²)`.

Source: Burgess, Davies and Thompson (2016), equation (3), which has no factor `1 / (1 − R²)`;
derived here. -/
theorem firstOrderBias_null_eq_ols (hK : 0 < K) (h : OverlapErrors S P e f) :
    firstOrderBias S P 0 e f =
      (S.olsNull * S.overlap / S.fParam) / (1 - S.rSquared) := by
  rw [firstOrderBias_eq hK h]
  have hA := S.geneticVariance_nonneg
  have h1 : 0 < S.geneticVariance + S.σX2 := by linarith [S.σX2_pos]
  have hσ := S.σX2_pos.ne'
  have hF : S.fParam ≠ 0 := by linarith [S.one_le_fParam]
  have h2 : 1 - S.rSquared = S.σX2 / (S.geneticVariance + S.σX2) := by
    unfold OverlapSetting.rSquared; field_simp; ring
  rw [h2]
  unfold OverlapSetting.olsNull
  field_simp
  ring

/-- The first-order bias under the causal null is `σ_XY / σ_X²` times the relative bias
`s / E(F)` of the overlap fraction `s`. -/
theorem firstOrderBias_null_eq_relativeBias (hK : 0 < K) (h : OverlapErrors S P e f) :
    firstOrderBias S P 0 e f = S.σXY / S.σX2 * relativeBias S.overlap S.fParam := by
  rw [firstOrderBias_eq hK h]
  unfold relativeBias
  have := S.σX2_pos.ne'
  field_simp
  ring

end Corollaries

end Domains.Biology.StatisticalGenetics.SampleOverlapBias
