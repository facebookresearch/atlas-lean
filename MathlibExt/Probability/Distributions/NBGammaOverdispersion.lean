/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.LogNormal
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Overdispersion in the negative binomial–gamma mixed model

For one cell, write `s = σ²` for the log-normal variance parameter and `c = π exp(xᵀβ)`
for the baseline mean. The subject effect is gamma, matched in its first two moments to
`exp(N(0,s))`, not normalized to mean one. Mixing a negative binomial count of mean `cω`
and size `φ` over this effect gives a marginal mean `m` and variance
`m + m² (exp(s) − 1) + m² exp(s) / φ`. In particular the cell contribution is not `m² / φ`.

Source: He et al., *Communications Biology* **4**, 629 (2021), Methods,
“The model specification in NEBULA”, equations (1)–(4), doi:10.1038/s42003-021-02146-6.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace MathlibExt.Probability.Distributions.NBGammaOverdispersion

/-- Shape of the gamma subject effect for variance component `s = σ² > 0`. -/
def shape (s : ℝ) : ℝ := 1 / (exp s - 1)

/-- Rate (not scale) of the gamma subject effect for `s = σ² > 0`. -/
def rate (s : ℝ) : ℝ := 1 / (exp (s / 2) * (exp s - 1))

/-- Law of one subject effect; the probability statements require `s > 0`. -/
def subjectLaw (s : ℝ) : Measure ℝ := gammaMeasure (shape s) (rate s)

private lemma gap_pos {s : ℝ} (hs : 0 < s) : 0 < exp s - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)

private lemma shape_pos {s : ℝ} (hs : 0 < s) : 0 < shape s := one_div_pos.mpr (gap_pos hs)

private lemma rate_pos {s : ℝ} (hs : 0 < s) : 0 < rate s :=
  one_div_pos.mpr (mul_pos (exp_pos _) (gap_pos hs))

private lemma exp_half_sq (s : ℝ) : exp (s / 2) ^ 2 = exp s := by
  rw [sq, ← exp_add]
  congr 1
  ring

/-- The specified gamma distribution is a probability law on the open parameter domain. -/
theorem isProbabilityMeasure_subjectLaw {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (subjectLaw s) :=
  isProbabilityMeasure_gammaMeasure (shape_pos hs) (rate_pos hs)

/-- The gamma subject effect has expectation `exp(s/2)`, not one. -/
theorem mean_subjectLaw {s : ℝ} (hs : 0 < s) : ∫ w, w ∂subjectLaw s = exp (s / 2) := by
  rw [subjectLaw, integral_id_gammaMeasure (shape_pos hs) (rate_pos hs), shape, rate]
  field_simp [(gap_pos hs).ne']

/-- The between-subject variance of the effect is `exp(s) (exp(s) − 1)`. -/
theorem variance_subjectLaw {s : ℝ} (hs : 0 < s) :
    variance id (subjectLaw s) = exp s * (exp s - 1) := by
  rw [subjectLaw, variance_id_gammaMeasure (shape_pos hs) (rate_pos hs), shape, rate]
  field_simp [(gap_pos hs).ne', exp_ne_zero]
  rw [exp_half_sq]

/-- The raw second moment of the gamma effect is `exp(s)²`. -/
theorem secondMoment_subjectLaw {s : ℝ} (hs : 0 < s) :
    ∫ w, w ^ 2 ∂subjectLaw s = exp s ^ 2 := by
  let := isProbabilityMeasure_subjectLaw hs
  have h := variance_eq_sub (μ := subjectLaw s) (memLp_id_gammaMeasure (shape_pos hs) (rate_pos hs))
  change variance id (subjectLaw s) = (∫ w, w ^ 2 ∂subjectLaw s) - (∫ w, w ∂subjectLaw s) ^ 2 at h
  rw [variance_subjectLaw hs, mean_subjectLaw hs, exp_half_sq] at h
  linarith

/-- The gamma effect matches the mean and variance of the exponential of an actual centered
Gaussian with variance `s`. This asserts equality of moments, not equality of laws. -/
theorem moments_match_logNormal {s : ℝ≥0} (hs : 0 < s) :
    (∫ w, w ∂subjectLaw s) = (∫ w, w ∂logNormalMeasure 0 s) ∧
      variance id (subjectLaw s) = variance id (logNormalMeasure 0 s) := by
  have hs' : 0 < (s : ℝ) := hs
  have hsq : ∫ w, w ^ 2 ∂logNormalMeasure 0 s = exp (s : ℝ) ^ 2 := by
    rw [logNormalMeasure, integral_map measurable_exp.aemeasurable (by fun_prop)]
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := s)) 2
    simp only [mgf, id_eq, zero_mul, zero_add] at h
    simp_rw [← exp_nat_mul]
    convert h using 2
    norm_num
    ring
  have hmem : MemLp id 2 (logNormalMeasure 0 s) := by
    apply (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    apply Integrable.of_integral_ne_zero
    exact hsq.trans_ne (pow_pos (exp_pos _) 2).ne'
  rw [mean_subjectLaw hs', integral_id_logNormalMeasure, zero_add, variance_subjectLaw hs',
    variance_eq_sub hmem]
  change _ ∧ _ = (∫ w, w ^ 2 ∂logNormalMeasure 0 s) - (∫ w, w ∂logNormalMeasure 0 s) ^ 2
  rw [hsq, integral_id_logNormalMeasure, zero_add, exp_half_sq]
  exact ⟨rfl, by ring⟩

/-- With size `φ > 0` and `c * w ≥ 0`, the conditional negative binomial law has mean `c * w`.
The positive part extends the kernel off the gamma support when `c ≥ 0`. Nonpositive sizes are
outside the model: `φ = 0` gives a point mass at zero, and for `φ < 0` the mass formula need
not define a probability law. -/
def countKernel (c φ : ℝ) : Kernel ℝ ℕ where
  toFun w := negBinomialMeasure φ (max (c * w) 0)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro t ht
    simp only [negBinomialMeasure, Measure.sum_apply _ ht, smul_apply, smul_eq_mul]
    apply Measurable.tsum
    intro k
    unfold negBinomialReal
    fun_prop

/-- For `c,w ≥ 0`, the positive part disappears from the defining measure. This is a negative
binomial distribution with mean `c * w` when `φ > 0`. -/
theorem countKernel_apply {c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) (φ : ℝ) :
    countKernel c φ w = negBinomialMeasure φ (c * w) := by
  change negBinomialMeasure φ (max (c * w) 0) = _
  rw [max_eq_left (mul_nonneg hc hw)]

/-- Marginal count measure obtained by mixing over the gamma subject effect. For `s > 0`,
`φ > 0` and `c ≥ 0` this is the model with conditional mean `c * w`. At `φ = 0` every
conditional draw is zero; no negative size represents an admissible model parameter. -/
def countLaw (s c φ : ℝ) : Measure ℕ := countKernel c φ ∘ₘ subjectLaw s

/-- The mixture has mass one for a positive variance component and positive NB size. -/
theorem isProbabilityMeasure_countLaw {s φ : ℝ} (hs : 0 < s) (hφ : 0 < φ) (c : ℝ) :
    IsProbabilityMeasure (countLaw s c φ) := by
  let := isProbabilityMeasure_subjectLaw hs
  have : IsMarkovKernel (countKernel c φ) :=
    ⟨fun w => isProbabilityMeasure_negBinomialMeasure hφ (le_max_right (c * w) 0)⟩
  unfold countLaw
  infer_instance

private lemma first_conditional {c φ w : ℝ} (hc : 0 ≤ c) (hφ : 0 < φ) (hw : 0 ≤ w) :
    Integrable (fun k : ℕ => (k : ℝ)) (countKernel c φ w) ∧
      (∫ k : ℕ, (k : ℝ) ∂countKernel c φ w) = c * w := by
  rw [countKernel_apply hc hw]
  exact integrable_and_integral_negBinomialMeasure_of_hasSum hφ (mul_nonneg hc hw)
    Nat.cast_nonneg (hasSum_mul_negBinomialReal hφ (mul_nonneg hc hw))

private lemma second_conditional {c φ w : ℝ} (hc : 0 ≤ c) (hφ : 0 < φ) (hw : 0 ≤ w) :
    Integrable (fun k : ℕ => (k : ℝ) ^ 2) (countKernel c φ w) ∧
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂countKernel c φ w) = c * w + (c * w) ^ 2 / φ + (c * w) ^ 2 := by
  rw [countKernel_apply hc hw]
  exact integrable_and_integral_negBinomialMeasure_of_hasSum hφ (mul_nonneg hc hw)
    (fun k => sq_nonneg (k : ℝ)) (hasSum_sq_negBinomialReal hφ (mul_nonneg hc hw))

/-- Mean of the conditional count law at a given nonnegative subject effect. -/
theorem mean_countKernel {c φ w : ℝ} (hc : 0 ≤ c) (hφ : 0 < φ) (hw : 0 ≤ w) :
    (∫ k : ℕ, (k : ℝ) ∂countKernel c φ w) = c * w := (first_conditional hc hφ hw).2

/-- The within-subject variance at effect `w` consists of Poisson noise plus NB excess. -/
theorem variance_countKernel {c φ w : ℝ} (hc : 0 ≤ c) (hφ : 0 < φ) (hw : 0 ≤ w) :
    variance (fun k : ℕ => (k : ℝ)) (countKernel c φ w) = c * w + (c * w) ^ 2 / φ := by
  have : IsProbabilityMeasure (countKernel c φ w) :=
    countKernel_apply hc hw φ ▸ isProbabilityMeasure_negBinomialMeasure hφ (mul_nonneg hc hw)
  obtain ⟨hi, he⟩ := second_conditional hc hφ hw
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi), mean_countKernel hc hφ hw]
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂countKernel c φ w) - _ = _
  rw [he, add_sub_cancel_right]

-- Integrate a nonnegative observable by conditioning on the gamma effect. Integrability of
-- the outer conditional moment rules out Bochner's default value for divergent integrals.
private lemma mixMoment {s c φ : ℝ} {f : ℕ → ℝ} {g : ℝ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hg : Integrable g (subjectLaw s))
    (h : ∀ w, 0 ≤ w → Integrable f (countKernel c φ w) ∧ (∫ k, f k ∂countKernel c φ w) = g w) :
    Integrable f (countLaw s c φ) ∧ (∫ k, f k ∂countLaw s c φ) = ∫ w, g w ∂subjectLaw s := by
  have ha : ∀ᵐ w ∂subjectLaw s, 0 ≤ w := ae_nonneg_gammaMeasure _ _
  have he : (fun w => ∫ k, f k ∂countKernel c φ w) =ᵐ[subjectLaw s] g :=
    ha.mono fun w hw => (h w hw).2
  have hi : Integrable f (countLaw s c φ) := by
    refine (Measure.integrable_comp_iff (κ := countKernel c φ)
      ((measurable_of_countable f).aestronglyMeasurable)).2 ⟨ha.mono fun w hw => (h w hw).1, ?_⟩
    simpa only [Real.norm_of_nonneg (hf _)] using hg.congr he.symm
  refine ⟨hi, ?_⟩
  unfold countLaw at hi ⊢
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  exact (Kernel.integral_comp hi).trans (integral_congr_ae he)

private lemma intMean {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Integrable (fun w => c * w) (subjectLaw s) :=
  (integrable_id_gammaMeasure (shape_pos hs) (rate_pos hs)).const_mul c

private lemma intSq {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Integrable (fun w => (c * w) ^ 2) (subjectLaw s) := by
  simpa only [mul_pow, subjectLaw] using
    (integrable_sq_gammaMeasure (shape_pos hs) (rate_pos hs)).const_mul (c ^ 2)

/-- Total expectation: mixing the conditional means `c w` gives `c exp(s/2)`. -/
theorem mean_countLaw {s c φ : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hφ : 0 < φ) :
    (∫ k : ℕ, (k : ℝ) ∂countLaw s c φ) = c * exp (s / 2) := by
  rw [(mixMoment Nat.cast_nonneg (intMean hs c) (fun _ => first_conditional hc hφ)).2,
    integral_const_mul, mean_subjectLaw hs]

private lemma ae_mean {s c φ : ℝ} (hc : 0 ≤ c) (hφ : 0 < φ) :
    (fun w => ∫ k : ℕ, (k : ℝ) ∂countKernel c φ w) =ᵐ[subjectLaw s] fun w => c * w :=
  (ae_nonneg_gammaMeasure _ _).mono fun _ hw => mean_countKernel hc hφ hw

private lemma ae_variance {s c φ : ℝ} (hc : 0 ≤ c) (hφ : 0 < φ) :
    (fun w => variance (fun k : ℕ => (k : ℝ)) (countKernel c φ w)) =ᵐ[subjectLaw s]
      fun w => c * w + (c * w) ^ 2 / φ :=
  (ae_nonneg_gammaMeasure _ _).mono fun _ hw => variance_countKernel hc hφ hw

/-- Total variance for this mixture: the average conditional variance plus the variance of
conditional means. Both terms use the actual conditional count laws. -/
theorem totalVariance {s c φ : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hφ : 0 < φ) :
    variance (fun k : ℕ => (k : ℝ)) (countLaw s c φ) =
      (∫ w, variance (fun k : ℕ => (k : ℝ)) (countKernel c φ w) ∂subjectLaw s) +
        variance (fun w => ∫ k : ℕ, (k : ℝ) ∂countKernel c φ w) (subjectLaw s) := by
  let := isProbabilityMeasure_countLaw hs hφ c
  let := isProbabilityMeasure_subjectLaw hs
  have hv := (intMean hs c).add ((intSq hs c).div_const φ)
  obtain ⟨hi, he⟩ := mixMoment (fun k : ℕ => sq_nonneg (k : ℝ)) (hv.add (intSq hs c))
    (fun _ => second_conditional hc hφ)
  have hm := (mixMoment Nat.cast_nonneg (intMean hs c) (fun _ => first_conditional hc hφ)).2
  have hL : MemLp (fun w : ℝ => c * w) 2 (subjectLaw s) :=
    (memLp_id_gammaMeasure (shape_pos hs) (rate_pos hs)).const_mul c
  rw [integral_congr_ae (ae_variance hc hφ), variance_congr (ae_mean hc hφ),
    variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi), variance_eq_sub hL, hm]
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂countLaw s c φ) - _ = _
  rw [he, integral_add' hv (intSq hs c)]
  exact add_sub_assoc _ _ _

/-- The within-subject contribution includes both Poisson noise and the factor `exp(s)/φ`;
the between-subject contribution is controlled by `exp(s) − 1` alone. -/
theorem variance_components {s c φ : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hφ : 0 < φ) :
    let m := ∫ k : ℕ, (k : ℝ) ∂countLaw s c φ
    (∫ w, variance (fun k : ℕ => (k : ℝ)) (countKernel c φ w) ∂subjectLaw s) =
        m + m ^ 2 * exp s / φ ∧
      variance (fun w => ∫ k : ℕ, (k : ℝ) ∂countKernel c φ w) (subjectLaw s) =
        m ^ 2 * (exp s - 1) := by
  dsimp only
  rw [mean_countLaw hs hc hφ, mul_pow, exp_half_sq, integral_congr_ae (ae_variance hc hφ),
    variance_congr (ae_mean hc hφ), integral_add (intMean hs c) ((intSq hs c).div_const φ),
    integral_const_mul, mean_subjectLaw hs, integral_div]
  constructor
  · simp_rw [mul_pow]
    rw [integral_const_mul, secondMoment_subjectLaw hs]
    ring
  · change variance (fun w => c * id w) (subjectLaw s) = _
    rw [variance_const_mul, variance_subjectLaw hs]
    ring

/-- The marginal variance in terms of the marginal mean `m`: Poisson noise, excess from
between subjects, and the mixed cell-level contribution, in that order. -/
theorem variance_countLaw {s c φ : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hφ : 0 < φ) :
    let m := ∫ k : ℕ, (k : ℝ) ∂countLaw s c φ
    variance (fun k : ℕ => (k : ℝ)) (countLaw s c φ) =
      m + m ^ 2 * (exp s - 1) + m ^ 2 * exp s / φ := by
  obtain ⟨hwithin, hbetween⟩ := variance_components hs hc hφ
  dsimp only
  rw [totalVariance hs hc hφ, hwithin, hbetween, add_right_comm]

/-- Equation (4) for one cell with library size `π > 0`, predictor row `x`, and coefficients
`β`. Here `s` denotes the variance component `σ²`, not its square root. -/
theorem marginal_moments {k : ℕ} (x β : Fin (k + 1) → ℝ) {lib s φ : ℝ}
    (hlib : 0 < lib) (hs : 0 < s) (hφ : 0 < φ) :
    let η := ∑ i, x i * β i
    let ν := countLaw s (lib * exp η) φ
    let m := ∫ n : ℕ, (n : ℝ) ∂ν
    m = lib * exp (η + s / 2) ∧
      variance (fun n : ℕ => (n : ℝ)) ν = m + m ^ 2 * (exp s - 1) + m ^ 2 * exp s / φ := by
  dsimp only
  have hc : 0 ≤ lib * exp (∑ i, x i * β i) := (mul_pos hlib (exp_pos _)).le
  refine ⟨?_, variance_countLaw hs hc hφ⟩
  rw [mean_countLaw hs hc hφ, exp_add, mul_assoc]

/-- **Overdispersion decomposition in the negative binomial–gamma mixed model.** With a single
variance component `s = σ² > 0`, the gamma and log-normal subject effects have the same mean
`exp(s/2)` and variance `exp(s) (exp(s) − 1)`. The resulting count has marginal mean
`lib * exp(xᵀβ + s/2)` and its variance splits into Poisson, subject, and cell contributions.
See He et al., *Communications Biology* 4, 629 (2021), Methods, equations (1)–(4). -/
theorem nbgmm_overdispersion_decomposition {k : ℕ} (x β : Fin (k + 1) → ℝ) {lib s φ : ℝ}
    (hlib : 0 < lib) (hs : 0 < s) (hφ : 0 < φ) :
    let γ := subjectLaw s
    let ℓ := logNormalMeasure 0 ⟨s, hs.le⟩
    let η := ∑ i, x i * β i
    let ν := countLaw s (lib * exp η) φ
    let m := ∫ n : ℕ, (n : ℝ) ∂ν
    ((∫ w, w ∂γ) = (∫ w, w ∂ℓ) ∧ (∫ w, w ∂γ) = exp (s / 2)) ∧
      (variance id γ = variance id ℓ ∧ variance id γ = exp s * (exp s - 1)) ∧
      m = lib * exp (η + s / 2) ∧
      variance (fun n : ℕ => (n : ℝ)) ν = m + m ^ 2 * (exp s - 1) + m ^ 2 * exp s / φ := by
  obtain ⟨hmean, hvar⟩ := moments_match_logNormal (s := ⟨s, hs.le⟩) hs
  exact ⟨⟨hmean, mean_subjectLaw hs⟩, ⟨hvar, variance_subjectLaw hs⟩,
    marginal_moments x β hlib hs hφ⟩

/-- The paper's conditional log link, written for a positive library size and positive effect. -/
theorem log_conditional_mean {lib w φ : ℝ} (η : ℝ) (hlib : 0 < lib) (hw : 0 < w)
    (hφ : 0 < φ) :
    log (∫ k : ℕ, (k : ℝ) ∂countKernel (lib * exp η) φ w) = log lib + η + log w := by
  have hc := mul_pos hlib (exp_pos η)
  rw [mean_countKernel hc.le hφ hw.le, log_mul hc.ne' hw.ne', log_mul hlib.ne' (exp_ne_zero _),
    log_exp]

/-- Marginalizing shifts the linear predictor by `s/2` on the log-mean scale. -/
theorem log_marginal_mean {lib s φ : ℝ} (η : ℝ) (hlib : 0 < lib) (hs : 0 < s)
    (hφ : 0 < φ) :
    log (∫ k : ℕ, (k : ℝ) ∂countLaw s (lib * exp η) φ) = log lib + η + s / 2 := by
  have hc := mul_pos hlib (exp_pos η)
  rw [mean_countLaw hs hc.le hφ, log_mul hc.ne' (exp_ne_zero _), log_mul hlib.ne' (exp_ne_zero _),
    log_exp, log_exp]

end MathlibExt.Probability.Distributions.NBGammaOverdispersion
