/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GammaMomentMatching
public import MathlibExt.Probability.Distributions.LogNormal
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Overdispersion in NEBULA's negative binomial–gamma mixed model

For one cell, let `π > 0` be its library size, `η = ∑ i, x i * β i` its linear predictor,
`s = σ² > 0` the variance of the reference Gaussian log effect, and `φ > 0` the NB size.
NEBULA fits a gamma effect `W` to the mean and variance of `exp(N(0, s))`. Conditional on
`W = w`, the count `Y` is negative binomial with mean `π exp(η) w` and size `φ`.
Its marginal mean is `m = π exp(η + s/2)` and its marginal variance is
`m + m² (exp(s) − 1) + m² exp(s) / φ`. The cell-level excess is not just `m² / φ`:
it depends on the second moment of the subject effect, not the square of its mean.

Source: He et al., *NEBULA is a fast negative binomial mixed model for differential or
co-expression analysis of large-scale multi-subject single-cell data*, Communications Biology
**4**, 629 (2021), Methods, “The model specification in NEBULA”, equations (1)–(4),
https://doi.org/10.1038/s42003-021-02146-6.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Domains.Biology.Omics.NBGammaOverdispersion

/-- For log-variance `s = σ² > 0`, the NEBULA subject effect `W` has the gamma law fitted to
mean `u = exp(s/2)` and variance `v = exp(s) (exp(s) − 1)`. Its shape is
`α = u²/v = 1/(exp(s) − 1)` and its rate is `λ = u/v = 1/(exp(s/2) (exp(s) − 1))`.
The formula is defined for all real `s`; both fitted parameters are zero at `s = 0` and
negative for `s < 0`. Neither case is a positive-parameter gamma fit. -/
def subjectLaw (s : ℝ) : Measure ℝ :=
  gammaMeasureOfMoments (exp (s / 2)) (exp s * (exp s - 1))

private lemma exp_half_sq (s : ℝ) : exp (s / 2) ^ 2 = exp s := by
  rw [sq, ← exp_add]
  congr 1
  ring

/-- The gamma fit to `u = exp(s/2)` and `v = exp(s) (exp(s) − 1)` has shape
`α = u²/v = 1/(exp(s) − 1)`. The identity holds for all real `s` with totalized division:
`α` is positive for `s > 0`, zero at `s = 0`, and negative for `s < 0`. -/
theorem shape (s : ℝ) : exp (s / 2) ^ 2 / (exp s * (exp s - 1)) = 1 / (exp s - 1) := by
  rw [exp_half_sq, ← div_div, div_self (exp_ne_zero _)]

/-- The gamma fit to `u = exp(s/2)` and `v = exp(s) (exp(s) − 1)` has rate (not scale)
`λ = u/v = 1/(exp(s/2) (exp(s) − 1))`. For all real `s` this is a totalized identity:
`λ` is positive for `s > 0`, zero at `s = 0`, and negative for `s < 0`. -/
theorem rate (s : ℝ) :
    exp (s / 2) / (exp s * (exp s - 1)) = 1 / (exp (s / 2) * (exp s - 1)) := by
  have h : exp s * (exp s - 1) = exp (s / 2) * (exp (s / 2) * (exp s - 1)) := by
    rw [← mul_assoc, ← sq, exp_half_sq]
  rw [h, ← div_div, div_self (exp_ne_zero _)]

private lemma subjectVar_pos {s : ℝ} (hs : 0 < s) : 0 < exp s * (exp s - 1) :=
  mul_pos (exp_pos _) (sub_pos.mpr (one_lt_exp_iff.mpr hs))

private lemma isProbabilityMeasure_subjectLaw {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (subjectLaw s) :=
  isProbabilityMeasure_gammaMeasureOfMoments (exp_pos _) (subjectVar_pos hs)

private lemma mean_subjectLaw {s : ℝ} (hs : 0 < s) : ∫ w, w ∂subjectLaw s = exp (s / 2) :=
  integral_id_gammaMeasureOfMoments (exp_pos _) (subjectVar_pos hs)

private lemma variance_subjectLaw {s : ℝ} (hs : 0 < s) :
    variance id (subjectLaw s) = exp s * (exp s - 1) :=
  variance_id_gammaMeasureOfMoments (exp_pos _) (subjectVar_pos hs)

private lemma memLp_id_subjectLaw {s : ℝ} (hs : 0 < s) : MemLp id 2 (subjectLaw s) :=
  memLp_id_gammaMeasure (div_pos (pow_pos (exp_pos _) _) (subjectVar_pos hs))
    (div_pos (exp_pos _) (subjectVar_pos hs))

/-- For the NEBULA gamma subject effect `W` with log-variance parameter `s > 0`, its raw
second moment is `E[W²] = exp(s)²`, whereas the square of its mean is `E[W]² = exp(s)`. -/
theorem integral_sq_subjectLaw {s : ℝ} (hs : 0 < s) :
    ∫ w, w ^ 2 ∂subjectLaw s = exp s ^ 2 := by
  let := isProbabilityMeasure_subjectLaw hs
  have h := variance_eq_sub (memLp_id_subjectLaw hs)
  change variance id (subjectLaw s) = (∫ w, w ^ 2 ∂subjectLaw s) - (∫ w, w ∂subjectLaw s) ^ 2 at h
  rw [variance_subjectLaw hs, mean_subjectLaw hs, exp_half_sq] at h
  linarith

/-- For `s > 0`, the gamma fit `W` and the log-normal effect `L = exp(Z)`, `Z ∼ N(0, s)`,
have equal means `E[W] = E[L] = exp(s/2)` and equal variances
`Var(W) = Var(L) = exp(s) (exp(s) − 1)`. This matches moments, not distributions. -/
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

/-- Conditional count measure at subject effect `w`: `NB(size = φ, mean = max(c w, 0))`.
For baseline `c ≥ 0`, effect `w ≥ 0` and size `φ > 0`, this is a probability law with
mean `μ = c w` and variance `μ + μ²/φ`. The positive part extends the kernel off the
subject support. At `φ = 0` it gives a point mass at zero; negative sizes are outside the model. -/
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

/-- If `c ≥ 0` and `w ≥ 0`, the conditional count measure is `negBinomialMeasure φ (c w)`
for every real `φ`, since `max(c w, 0) = c w`. On the model domain `φ > 0` this is the
negative binomial probability law with size `φ` and mean `c w`. -/
theorem countKernel_apply {c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) (φ : ℝ) :
    countKernel c φ w = negBinomialMeasure φ (c * w) := by
  change negBinomialMeasure φ (max (c * w) 0) = _
  rw [max_eq_left (mul_nonneg hc hw)]

/-- Marginal count measure: draw the gamma effect `W` fitted to mean `exp(s/2)` and variance
`exp(s) (exp(s) − 1)`, then draw `Y` from the negative binomial kernel with size `φ` and
mean `max(c W, 0)`. For `s > 0`, `c ≥ 0` and `φ > 0`, `m = E[Y] = c exp(s/2)` and
`Var(Y) = m + m² (exp(s) − 1) + m² exp(s) / φ`. Size zero gives zero counts, not this formula. -/
def countLaw (s c φ : ℝ) : Measure ℕ := countKernel c φ ∘ₘ subjectLaw s

/-- For `s > 0`, `φ > 0` and every real baseline `c`, the gamma mixture of conditional
negative binomial laws with mean `max(c W, 0)` has total mass `P(Y ∈ ℕ) = 1`. -/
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

/-- For a nonnegative baseline `c ≥ 0`, subject effect `w ≥ 0`, and negative binomial size
`φ > 0`, the conditional count mean is `E[Y | W = w] = c w`. -/
theorem mean_countKernel {c φ w : ℝ} (hc : 0 ≤ c) (hφ : 0 < φ) (hw : 0 ≤ w) :
    (∫ k : ℕ, (k : ℝ) ∂countKernel c φ w) = c * w := (first_conditional hc hφ hw).2

/-- For baseline `c ≥ 0`, subject effect `w ≥ 0`, and negative binomial size `φ > 0`,
the conditional count variance is `Var(Y | W = w) = c w + (c w)²/φ`. -/
theorem variance_countKernel {c φ w : ℝ} (hc : 0 ≤ c) (hφ : 0 < φ) (hw : 0 ≤ w) :
    variance (fun k : ℕ => (k : ℝ)) (countKernel c φ w) = c * w + (c * w) ^ 2 / φ := by
  have : IsProbabilityMeasure (countKernel c φ w) :=
    countKernel_apply hc hw φ ▸ isProbabilityMeasure_negBinomialMeasure hφ (mul_nonneg hc hw)
  obtain ⟨hi, he⟩ := second_conditional hc hφ hw
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi), mean_countKernel hc hφ hw]
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂countKernel c φ w) - _ = _
  rw [he, add_sub_cancel_right]

-- Integrability of the outer conditional moment rules out the default Bochner value for divergence.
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
    Integrable (fun w => c * w) (subjectLaw s) := by
  let := isProbabilityMeasure_subjectLaw hs
  exact ((memLp_id_subjectLaw hs).integrable (by norm_num)).const_mul c

private lemma intSq {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Integrable (fun w => (c * w) ^ 2) (subjectLaw s) := by
  have h := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1 (memLp_id_subjectLaw hs)
  simpa only [mul_pow, id_eq] using h.const_mul (c ^ 2)

/-- For `s > 0`, `c ≥ 0` and `φ > 0`, mixing the conditional count mean `c W` over the gamma
subject effect gives the marginal mean `E[Y] = c E[W] = c exp(s/2)`. -/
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

/-- For `s > 0`, `c ≥ 0` and `φ > 0`, the count `Y` mixed over the gamma subject effect `W`
satisfies `Var(Y) = E[Var(Y | W)] + Var(E[Y | W])`, with conditional mean `c W` and
conditional variance `c W + (c W)²/φ`. -/
theorem variance_countLaw_eq_total_variance {s c φ : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hφ : 0 < φ) :
    variance (fun k : ℕ => (k : ℝ)) (countLaw s c φ) =
      (∫ w, variance (fun k : ℕ => (k : ℝ)) (countKernel c φ w) ∂subjectLaw s) +
        variance (fun w => ∫ k : ℕ, (k : ℝ) ∂countKernel c φ w) (subjectLaw s) := by
  let := isProbabilityMeasure_countLaw hs hφ c
  let := isProbabilityMeasure_subjectLaw hs
  have hv := (intMean hs c).add ((intSq hs c).div_const φ)
  obtain ⟨hi, he⟩ := mixMoment (fun k : ℕ => sq_nonneg (k : ℝ)) (hv.add (intSq hs c))
    (fun _ => second_conditional hc hφ)
  have hm := (mixMoment Nat.cast_nonneg (intMean hs c) (fun _ => first_conditional hc hφ)).2
  have hL : MemLp (fun w : ℝ => c * w) 2 (subjectLaw s) := (memLp_id_subjectLaw hs).const_mul c
  rw [integral_congr_ae (ae_variance hc hφ), variance_congr (ae_mean hc hφ),
    variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 hi), variance_eq_sub hL, hm]
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂countLaw s c φ) - _ = _
  rw [he, integral_add' hv (intSq hs c)]
  exact add_sub_assoc _ _ _

/-- For `s > 0`, `c ≥ 0` and `φ > 0`, let `m = E[Y] = c exp(s/2)` for the mixed count `Y`.
The mean within-subject variance is `E[Var(Y | W)] = m + m² exp(s) / φ`, and the
between-subject variance of conditional means is `Var(E[Y | W]) = m² (exp(s) − 1)`. -/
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
    rw [integral_const_mul, integral_sq_subjectLaw hs]
    ring
  · change variance (fun w => c * id w) (subjectLaw s) = _
    rw [variance_const_mul, variance_subjectLaw hs]
    ring

/-- For `s > 0`, `c ≥ 0` and `φ > 0`, a gamma-mixed negative binomial count `Y` of mean
`m = E[Y] = c exp(s/2)` has variance `m + m² (exp(s) − 1) + m² exp(s) / φ`.
The three terms are the Poisson, between-subject and cell-level contributions, respectively. -/
theorem variance_countLaw {s c φ : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hφ : 0 < φ) :
    let m := ∫ k : ℕ, (k : ℝ) ∂countLaw s c φ
    variance (fun k : ℕ => (k : ℝ)) (countLaw s c φ) =
      m + m ^ 2 * (exp s - 1) + m ^ 2 * exp s / φ := by
  obtain ⟨hwithin, hbetween⟩ := variance_components hs hc hφ
  dsimp only
  rw [variance_countLaw_eq_total_variance hs hc hφ, hwithin, hbetween, add_right_comm]

/-- Marginal moments for one cell: let `π = lib > 0` be its library size, `s = σ² > 0` the
log-variance parameter, `φ > 0` the negative binomial size, and `η = ∑ i, x i * β i` over
`i : Fin (k + 1)`. For the count `Y` with baseline `π exp(η)`, `m = E[Y] = π exp(η + s/2)`
and `Var(Y) = m + m² (exp(s) − 1) + m² exp(s) / φ`. -/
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

/-- **Overdispersion decomposition in NEBULA.** For one cell, let `π = lib > 0` be its library
size, `s = σ² > 0` the log-variance parameter, `φ > 0` the negative binomial size, and
`η = ∑ i, x i * β i` over `i : Fin (k + 1)`. The gamma subject effect `W` with shape
`1/(exp(s) − 1)` and rate `1/(exp(s/2) (exp(s) − 1))` and the log-normal effect `exp(N(0, s))`
both have mean `exp(s/2)` and variance `exp(s) (exp(s) − 1)`. Given `W = w`, the count `Y`
has negative binomial mean `π exp(η) w` and size `φ`. Its marginal mean is
`m = E[Y] = π exp(η + s/2)` and its variance is `m + m² (exp(s) − 1) + m² exp(s) / φ`:
Poisson variation, between-subject excess, and cell-level excess averaged over subjects.
Source: He et al., *Communications Biology* **4**, 629 (2021), Methods, equations (1)–(4),
https://doi.org/10.1038/s42003-021-02146-6. -/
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

/-- For library size `π = lib > 0`, subject effect `w > 0`, real predictor `η` and NB size
`φ > 0`, the conditional log mean is `log E[Y | W = w] = log π + η + log w`.
This is the log of the conditional mean, not the conditional expectation of `log Y`. -/
theorem log_conditional_mean {lib w φ : ℝ} (η : ℝ) (hlib : 0 < lib) (hw : 0 < w)
    (hφ : 0 < φ) :
    log (∫ k : ℕ, (k : ℝ) ∂countKernel (lib * exp η) φ w) = log lib + η + log w := by
  have hc := mul_pos hlib (exp_pos η)
  rw [mean_countKernel hc.le hφ hw.le, log_mul hc.ne' hw.ne', log_mul hlib.ne' (exp_ne_zero _),
    log_exp]

/-- For library size `π = lib > 0`, log-variance parameter `s > 0`, NB size `φ > 0` and real
predictor `η`, the log of the marginal count mean is `log E[Y] = log π + η + s/2`. -/
theorem log_marginal_mean {lib s φ : ℝ} (η : ℝ) (hlib : 0 < lib) (hs : 0 < s)
    (hφ : 0 < φ) :
    log (∫ k : ℕ, (k : ℝ) ∂countLaw s (lib * exp η) φ) = log lib + η + s / 2 := by
  have hc := mul_pos hlib (exp_pos η)
  rw [mean_countLaw hs hc.le hφ, log_mul hc.ne' (exp_ne_zero _), log_mul hlib.ne' (exp_ne_zero _),
    log_exp, log_exp]

end Domains.Biology.Omics.NBGammaOverdispersion
