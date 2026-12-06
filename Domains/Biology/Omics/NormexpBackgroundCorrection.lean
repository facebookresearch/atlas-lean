/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Basic
public import MathlibExt.Probability.Causality.MissingData.GaussianSelection
public import MathlibExt.Probability.Distributions.NormalExponentialSaddlepoint
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Probability.Kernel.Composition.WithDensity
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Normal–exponential convolution: densities and the posterior mean of the signal

The normexp model of microarray background correction (Silver, Ritchie and Smyth, 2009) writes
the background-subtracted intensity of one channel as `X = B + S`, for measurable real random
variables `B` and `S` on a probability space: the residual background `B` is Gaussian with mean
`μ` and variance `σ ^ 2`, and the signal `S`, independent of `B`, is exponential with mean `α`
(rate `α⁻¹`). Let `μ` be real, `σ > 0` and `α > 0`, write `φ` and `Φ` for the standard normal
density and distribution function, and `m(x) = x - μ - σ ^ 2 / α`. Then:

* the law of `(X, S)` has the density
  `(1 / (α * σ)) * exp (-(x - μ) / α + σ ^ 2 / (2 * α ^ 2)) * φ ((s - m(x)) / σ)` at `(x, s)`
  with `s > 0`, and `0` at `(x, s)` with `s ≤ 0`;
* the law of `X` has the density
  `(1 / α) * exp (-(x - μ) / α + σ ^ 2 / (2 * α ^ 2)) * Φ (m(x) / σ)`;
* for almost every real `x`, the conditional distribution of `S` given `X = x` is the Gaussian
  law with mean `m(x)` and variance `σ ^ 2` conditioned on `(0, ∞)`, whose mean is
  `g(x) = m(x) + σ * φ (m(x) / σ) / Φ (m(x) / σ)`;
* the conditional expectation of `S` given `X` is `g(X)` almost surely, and `g(x) > 0` for every
  real `x`;
* for every `θ < 1 / α`, the cumulant generating function of `X` at `θ` is
  `μ * θ + σ ^ 2 * θ ^ 2 / 2 - log (1 - α * θ)`.

`normexp_convolution_density_posterior_mean` states all of this.

## Implementation notes

* A density is stated through the law it gives: the law of `(X, S)` under `P` is Lebesgue measure
  on `ℝ × ℝ` with the density above (`HasLaw _ (volume.withDensity _) P`), and likewise for `X`.
* The conditional distribution of `S` given `X = x` is Mathlib's regular conditional
  distribution `condDistrib S X P`, which is determined up to a null set of the law of `X`. That
  law and Lebesgue measure have the same null sets here, so the conditional law and its mean are
  stated for almost every real `x`. The conditional expectation `P[S | σ(X)]` is stated too.
* The Gaussian law is `gaussianReal μ (σ ^ 2).toNNReal`, the exponential law is
  `expMeasure α⁻¹`, and `φ (t) / Φ (t)` is `inverseMillsRatio t`.
* The proof multiplies the two densities, moves the product by the shear `(b, s) ↦ (b + s, s)`
  and completes the square in `s`. The joint law is then the law of `X` composed with the kernel
  of truncated Gaussian laws, which identifies the conditional distribution; the mean of a
  truncated Gaussian law is `integral_cond_selectionError_eq` after standardization.

## References

* J. D. Silver, M. E. Ritchie and G. K. Smyth, *Microarray background correction: maximum
  likelihood estimation for the normal–exponential convolution*, Biostatistics 10 (2009),
  352–363, Sections 2.1, 2.2 and 2.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Causality.MissingData (inverseMillsRatio
  integral_cond_selectionError_eq)
open scoped ENNReal NNReal

namespace Domains.Biology.Omics.NormexpBackgroundCorrection

/-! ### The Gaussian law with variance `σ ^ 2` -/

/-- The variance `σ ^ 2`, as a nonnegative real, has real value `σ ^ 2`. -/
private lemma coe_var (σ : ℝ) : (((σ ^ 2).toNNReal : ℝ≥0) : ℝ) = σ ^ 2 :=
  Real.coe_toNNReal _ (sq_nonneg σ)

private lemma var_ne_zero {σ : ℝ} (hσ : 0 < σ) : (σ ^ 2).toNNReal ≠ 0 := by
  rw [ne_eq, Real.toNNReal_eq_zero, not_le]
  positivity

private lemma sqrt_var {σ : ℝ} (hσ : 0 < σ) : √(((σ ^ 2).toNNReal : ℝ≥0) : ℝ) = σ := by
  rw [coe_var, Real.sqrt_sq hσ.le]

/-- The standard normal distribution function is positive. -/
private lemma cdf_std_pos (t : ℝ) : 0 < cdf (gaussianReal 0 1) t :=
  (cdf_nonneg _ (t - 1)).trans_lt (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith))

/-- The Gaussian density with variance `σ ^ 2` in terms of the standard normal density. -/
private lemma gaussianPDFReal_eq_std {σ : ℝ} (hσ : 0 < σ) (m s : ℝ) :
    gaussianPDFReal m (σ ^ 2).toNNReal s = σ⁻¹ * gaussianPDFReal 0 1 ((s - m) / σ) := by
  simp only [gaussianPDFReal, coe_var, NNReal.coe_one, mul_one, sub_zero]
  rw [show 2 * Real.pi * σ ^ 2 = (2 * Real.pi) * σ ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_inv, div_pow]
  have hσ' : σ ≠ 0 := hσ.ne'
  rw [show -(s - m) ^ 2 / (2 * σ ^ 2) = -((s - m) ^ 2 / σ ^ 2) / 2 by field_simp]
  ring

/-- The mass that the Gaussian law with mean `m` and variance `σ ^ 2` gives to `(0, ∞)`. -/
private lemma gaussianReal_Ioi_zero {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    gaussianReal m (σ ^ 2).toNNReal (Ioi 0) = ENNReal.ofReal (cdf (gaussianReal 0 1) (m / σ)) := by
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
    cdf_gaussianReal_eq_std _ _ (var_ne_zero hσ), sqrt_var hσ, zero_sub, neg_div,
    cdf_gaussianReal_neg, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 (cdf_le_one _ _))]
  ring_nf

private lemma gaussianReal_Ioi_zero_ne_zero {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    gaussianReal m (σ ^ 2).toNNReal (Ioi 0) ≠ 0 := by
  rw [gaussianReal_Ioi_zero hσ]
  exact (ENNReal.ofReal_pos.2 (cdf_std_pos _)).ne'

/-- The mean of the Gaussian law with mean `m` and variance `σ ^ 2` conditioned on `(0, ∞)`:
`m + σ * φ (m / σ) / Φ (m / σ)`. -/
private lemma integral_cond_gaussianReal_Ioi_zero {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    ∫ s, s ∂(gaussianReal m (σ ^ 2).toNNReal)[|Ioi 0] = m + σ * inverseMillsRatio (m / σ) := by
  set N := gaussianReal m (σ ^ 2).toNNReal
  have hv := var_ne_zero hσ
  have hns : NullSingletonClass N := nullSingletonClass_gaussianReal hv
  have hu : HasLaw (fun s : ℝ ↦ (s - m) / σ) (gaussianReal 0 1) N := by
    have h := gaussianReal_div_const (gaussianReal_sub_const (HasLaw.id (μ := N)) m) σ
    have e1 : (m - m) / σ = 0 := by simp
    have e2 : (σ ^ 2).toNNReal / NNReal.mk (σ ^ 2) (sq_nonneg σ) = 1 := by
      rw [← NNReal.coe_inj]
      simp only [NNReal.coe_div, coe_var, NNReal.coe_mk, NNReal.coe_one]
      exact div_self (pow_ne_zero 2 hσ.ne')
    rw [e1, e2] at h
    exact h
  have key := integral_cond_selectionError_eq (c := m / σ) hu (by fun_prop)
  have hset : {s : ℝ | -(m / σ) ≤ (s - m) / σ} = Ici 0 := by
    ext s
    change -(m / σ) ≤ (s - m) / σ ↔ 0 ≤ s
    rw [← neg_div, div_le_div_iff_of_pos_right hσ]
    constructor <;> intro h <;> linarith
  rw [hset] at key
  have hcongr : N[|Ioi 0] = N[|Ici 0] := by
    have hae : Ioi (0 : ℝ) =ᵐ[N] Ici 0 := Ioi_ae_eq_Ici
    change (N (Ioi 0))⁻¹ • N.restrict (Ioi 0) = (N (Ici 0))⁻¹ • N.restrict (Ici 0)
    rw [measure_congr hae, Measure.restrict_congr_set hae]
  rw [hcongr]
  have hNIci : N (Ici 0) ≠ 0 := by
    rw [← measure_congr (Ioi_ae_eq_Ici (μ := N))]
    exact gaussianReal_Ioi_zero_ne_zero hσ m
  have : IsProbabilityMeasure N[|Ici 0] := cond_isProbabilityMeasure hNIci
  have hidN : Integrable (fun s : ℝ ↦ s) N := memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hint : Integrable (fun s : ℝ ↦ (s - m) / σ) N[|Ici 0] := by
    have : Integrable (fun s : ℝ ↦ (s - m) / σ) N := (hidN.sub (integrable_const m)).div_const σ
    exact (this.restrict).smul_measure (ENNReal.inv_ne_top.2 hNIci)
  calc ∫ s, s ∂N[|Ici 0] = ∫ s, (m + σ * ((s - m) / σ)) ∂N[|Ici 0] := by
        congr 1
        funext s
        field_simp
        ring
    _ = m + σ * ∫ s, (s - m) / σ ∂N[|Ici 0] := by
        rw [integral_add (integrable_const _) (hint.const_mul _), integral_const,
          integral_const_mul]
        simp
    _ = m + σ * inverseMillsRatio (m / σ) := by rw [key]

/-- The mean of the Gaussian law with mean `m` and variance `σ ^ 2` conditioned on `(0, ∞)` is
positive. -/
private lemma integral_cond_gaussianReal_Ioi_zero_pos {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    0 < ∫ s, s ∂(gaussianReal m (σ ^ 2).toNNReal)[|Ioi 0] := by
  set N := gaussianReal m (σ ^ 2).toNNReal
  have hN0 : N (Ioi 0) ≠ 0 := gaussianReal_Ioi_zero_ne_zero hσ m
  have : IsProbabilityMeasure N[|Ioi 0] := cond_isProbabilityMeasure hN0
  have hidN : Integrable (fun s : ℝ ↦ s) N := memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hint : Integrable (fun s : ℝ ↦ s) N[|Ioi 0] :=
    (hidN.restrict).smul_measure (ENNReal.inv_ne_top.2 hN0)
  have hnn : 0 ≤ᵐ[N[|Ioi 0]] fun s : ℝ ↦ s :=
    (ae_cond_mem (s := Ioi (0 : ℝ)) measurableSet_Ioi).mono fun s hs ↦ le_of_lt hs
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  calc (0 : ℝ≥0∞) < 1 := one_pos
    _ = N[|Ioi 0] (Ioi 0) := (cond_apply_self hN0 (measure_ne_top _ _)).symm
    _ ≤ N[|Ioi 0] (Function.support fun s : ℝ ↦ s) := measure_mono fun s hs ↦ hs.ne'

/-! ### Completing the square -/

/-- Completing the square in `s`: the Gaussian density of `x - s` times the exponential density
of `s`. -/
private lemma gaussianPDFReal_sub_mul_exp {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x s : ℝ) :
    gaussianPDFReal μ (σ ^ 2).toNNReal (x - s) * (α⁻¹ * Real.exp (-(α⁻¹ * s))) =
      1 / α * Real.exp (-(x - μ) / α + σ ^ 2 / (2 * α ^ 2)) *
        gaussianPDFReal (x - μ - σ ^ 2 / α) (σ ^ 2).toNNReal s := by
  simp only [gaussianPDFReal, coe_var]
  have hσ' : σ ≠ 0 := hσ.ne'
  have hα' : α ≠ 0 := hα.ne'
  have h : -(x - s - μ) ^ 2 / (2 * σ ^ 2) + -(α⁻¹ * s) =
      -(x - μ) / α + σ ^ 2 / (2 * α ^ 2) + -(s - (x - μ - σ ^ 2 / α)) ^ 2 / (2 * σ ^ 2) := by
    field_simp
    ring
  calc (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - s - μ) ^ 2 / (2 * σ ^ 2)) *
        (α⁻¹ * Real.exp (-(α⁻¹ * s)))
      = (√(2 * Real.pi * σ ^ 2))⁻¹ * α⁻¹ *
          Real.exp (-(x - s - μ) ^ 2 / (2 * σ ^ 2) + -(α⁻¹ * s)) := by
        rw [Real.exp_add]
        ring
    _ = _ := by
        rw [h, Real.exp_add]
        ring

/-! ### The densities -/

-- The exponential density of rate `α⁻¹`, vanishing on `(-∞, 0]`.
private noncomputable def expDensity (α s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < s then α⁻¹ * Real.exp (-(α⁻¹ * s)) else 0)

private lemma measurable_expDensity (α : ℝ) : Measurable (expDensity α) := by
  unfold expDensity
  refine Measurable.ennreal_ofReal (Measurable.ite measurableSet_Ioi ?_ measurable_const)
  fun_prop

private lemma expMeasure_eq_withDensity (α : ℝ) :
    expMeasure α⁻¹ = volume.withDensity (expDensity α) := by
  change volume.withDensity (exponentialPDF α⁻¹) = _
  refine withDensity_congr_ae ?_
  have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with s hs
  rw [exponentialPDF_eq, expDensity]
  congr 1
  rcases lt_trichotomy s 0 with h | h | h
  · simp [not_le.2 h, not_lt.2 h.le]
  · exact absurd h hs
  · simp [h.le, h]

-- The joint density of the observation and the signal.
private noncomputable def jointDensity (μ σ α x s : ℝ) : ℝ :=
  if 0 < s then 1 / (α * σ) * Real.exp (-(x - μ) / α + σ ^ 2 / (2 * α ^ 2)) *
    gaussianPDFReal 0 1 ((s - (x - μ - σ ^ 2 / α)) / σ) else 0

-- The marginal density of the observation.
private noncomputable def margDensity (μ σ α x : ℝ) : ℝ :=
  1 / α * Real.exp (-(x - μ) / α + σ ^ 2 / (2 * α ^ 2)) *
    cdf (gaussianReal 0 1) ((x - μ - σ ^ 2 / α) / σ)

-- The density of the signal given the observation `x`.
private noncomputable def condDensity (μ σ α x s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < s then gaussianPDFReal (x - μ - σ ^ 2 / α) (σ ^ 2).toNNReal s /
    cdf (gaussianReal 0 1) ((x - μ - σ ^ 2 / α) / σ) else 0)

private lemma margDensity_pos {μ σ α : ℝ} (hα : 0 < α) (x : ℝ) : 0 < margDensity μ σ α x := by
  unfold margDensity
  have := cdf_std_pos ((x - μ - σ ^ 2 / α) / σ)
  positivity

private lemma measurable_margDensity (μ σ α : ℝ) : Measurable (margDensity μ σ α) := by
  unfold margDensity
  have hcdf : Measurable (cdf (gaussianReal 0 1)) := (cdf (gaussianReal 0 1)).mono.measurable
  exact (measurable_const.mul (by fun_prop)).mul (hcdf.comp (by fun_prop))

private lemma measurable_condDensity (μ σ α : ℝ) :
    Measurable (Function.uncurry (condDensity μ σ α)) := by
  change Measurable fun p : ℝ × ℝ ↦ condDensity μ σ α p.1 p.2
  unfold condDensity
  have hcdf : Measurable (cdf (gaussianReal 0 1)) := (cdf (gaussianReal 0 1)).mono.measurable
  refine Measurable.ennreal_ofReal (Measurable.ite (measurableSet_lt measurable_const
    measurable_snd) (Measurable.div ?_ (hcdf.comp (by fun_prop))) measurable_const)
  exact measurable_uncurry_gaussianPDFReal.comp
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1 - μ - σ ^ 2 / α, (σ ^ 2).toNNReal, p.2))

/-- The density of `(B + S, S)` is the normexp joint density. -/
private lemma density_eq_jointDensity {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x s : ℝ) :
    gaussianPDF μ (σ ^ 2).toNNReal (x - s) * expDensity α s =
      ENNReal.ofReal (jointDensity μ σ α x s) := by
  rw [gaussianPDF, expDensity, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), jointDensity]
  congr 1
  split_ifs with hs
  · rw [gaussianPDFReal_sub_mul_exp hσ hα, gaussianPDFReal_eq_std hσ]
    field_simp
  · simp

/-- The joint density factors as the marginal density times the conditional density. -/
private lemma density_eq_mul {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x s : ℝ) :
    gaussianPDF μ (σ ^ 2).toNNReal (x - s) * expDensity α s =
      ENNReal.ofReal (margDensity μ σ α x) * condDensity μ σ α x s := by
  rw [gaussianPDF, expDensity, condDensity,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (margDensity_pos hα x).le]
  congr 1
  split_ifs with hs
  · rw [gaussianPDFReal_sub_mul_exp hσ hα, margDensity]
    have := (cdf_std_pos ((x - μ - σ ^ 2 / α) / σ)).ne'
    generalize cdf (gaussianReal 0 1) ((x - μ - σ ^ 2 / α) / σ) = c at this ⊢
    field_simp
  · simp

/-! ### The kernel of the signal given the observation -/

private noncomputable def signalKernel (μ σ α : ℝ) : Kernel ℝ ℝ :=
  (Kernel.const ℝ volume).withDensity (condDensity μ σ α)

private lemma signalKernel_apply (μ σ α x : ℝ) :
    signalKernel μ σ α x = volume.withDensity (condDensity μ σ α x) := by
  rw [signalKernel, Kernel.withDensity_apply _ (measurable_condDensity μ σ α), Kernel.const_apply]

/-- The kernel is the Gaussian law with mean `x - μ - σ ^ 2 / α` and variance `σ ^ 2`
conditioned on `(0, ∞)`. -/
private lemma signalKernel_apply_eq_cond {μ σ α : ℝ} (hσ : 0 < σ) (x : ℝ) :
    signalKernel μ σ α x = (gaussianReal (x - μ - σ ^ 2 / α) (σ ^ 2).toNNReal)[|Ioi 0] := by
  set m := x - μ - σ ^ 2 / α
  have hv := var_ne_zero hσ
  have hpos := cdf_std_pos (m / σ)
  have hcond : (gaussianReal m (σ ^ 2).toNNReal)[|Ioi 0] =
      (gaussianReal m (σ ^ 2).toNNReal (Ioi 0))⁻¹ •
        (gaussianReal m (σ ^ 2).toNNReal).restrict (Ioi 0) := rfl
  rw [hcond, gaussianReal_Ioi_zero hσ, gaussianReal_of_var_ne_zero _ hv,
    restrict_withDensity measurableSet_Ioi, ← withDensity_indicator measurableSet_Ioi,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hpos).ne'),
    signalKernel_apply]
  congr 1
  funext s
  simp only [condDensity, Pi.smul_apply, smul_eq_mul, indicator, mem_Ioi, gaussianPDF]
  split_ifs with hs
  · rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.div_eq_inv_mul]
  · simp

private lemma isMarkovKernel_signalKernel {μ σ α : ℝ} (hσ : 0 < σ) :
    IsMarkovKernel (signalKernel μ σ α) :=
  ⟨fun x ↦ by
    rw [signalKernel_apply_eq_cond hσ]
    exact cond_isProbabilityMeasure (gaussianReal_Ioi_zero_ne_zero hσ _)⟩

/-- The joint density, factored, is the composition product of the marginal law and the
kernel. -/
private lemma withDensity_eq_compProd (μ σ α : ℝ) :
    (volume : Measure (ℝ × ℝ)).withDensity
        (fun p ↦ ENNReal.ofReal (margDensity μ σ α p.1) * condDensity μ σ α p.1 p.2) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (margDensity μ σ α x)) ⊗ₘ
        signalKernel μ σ α := by
  have : IsSFiniteKernel ((Kernel.const ℝ volume).withDensity (condDensity μ σ α)) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
  rw [signalKernel, Measure.withDensity_compProd_withDensity (κ := Kernel.const ℝ volume)
    (measurable_margDensity μ σ α).ennreal_ofReal (measurable_condDensity μ σ α),
    Measure.compProd_const, ← Measure.volume_eq_prod]

/-! ### The shear `(b, s) ↦ (b + s, s)` -/

private def shear : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable fun z : ℝ × ℝ ↦ (z.1 + z.2, z.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun z : ℝ × ℝ ↦ (z.1 - z.2, z.2)
    fun_prop

private lemma measurePreserving_shear : MeasurePreserving shear volume volume := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_add_prod volume volume

private lemma map_withDensity_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (f : α → ℝ≥0∞) : (μ.withDensity f).map e = ν.withDensity (f ∘ e.symm) := by
  ext A hA
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA, ← he.setLIntegral_comp_preimage_emb e.measurableEmbedding]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]

/-! ### The normexp model -/

/-- **Normal–exponential convolution density and signal posterior mean.** Let `P` be a
probability measure on `Ω`, let `μ` be real, `σ > 0` and `α > 0`, and let `B` and `S` be
independent measurable real random variables, `B` Gaussian with mean `μ` and variance `σ ^ 2`
and `S` exponential with rate `α⁻¹`, that is with mean `α`. Write `X = B + S`, `φ` and `Φ` for
the standard normal density and distribution function, and `m(x) = x - μ - σ ^ 2 / α`. Then:

* the law of `(X, S)` has density, with respect to Lebesgue measure on `ℝ × ℝ`,
  `(1 / (α * σ)) * exp (-(x - μ) / α + σ ^ 2 / (2 * α ^ 2)) * φ ((s - m(x)) / σ)` at `(x, s)`
  with `s > 0`, and `0` at `(x, s)` with `s ≤ 0`;
* the law of `X` has density
  `(1 / α) * exp (-(x - μ) / α + σ ^ 2 / (2 * α ^ 2)) * Φ (m(x) / σ)`;
* for almost every real `x`, the conditional distribution of `S` given `X = x` (`condDistrib`)
  is the Gaussian law with mean `m(x)` and variance `σ ^ 2` conditioned on `(0, ∞)`, and its
  mean is `g(x) = m(x) + σ * φ (m(x) / σ) / Φ (m(x) / σ)`, written with
  `inverseMillsRatio t = φ (t) / Φ (t)`;
* the conditional expectation of `S` given `X` is `g(X)` almost surely;
* `g(x) > 0` for every real `x`;
* for every `θ < 1 / α`, the cumulant generating function of `X` at `θ` is
  `μ * θ + σ ^ 2 * θ ^ 2 / 2 - log (1 - α * θ)`.

Silver, Ritchie and Smyth (2009) give the joint and marginal densities, the conditional law and
the conditional mean in Section 2.1, Eqs. (2.1)–(2.4), the cumulant generating function in
Section 2.2, and the positivity of the corrected intensities in Section 2.4. -/
theorem normexp_convolution_density_posterior_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B S : Ω → ℝ} {μ σ α : ℝ} (hσ : 0 < σ)
    (hα : 0 < α) (hBm : Measurable B) (hSm : Measurable S)
    (hB : HasLaw B (gaussianReal μ (σ ^ 2).toNNReal) P) (hS : HasLaw S (expMeasure α⁻¹) P)
    (hBS : IndepFun B S P) :
    HasLaw (fun ω ↦ (B ω + S ω, S ω))
        (volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal
          (if 0 < p.2 then 1 / (α * σ) * Real.exp (-(p.1 - μ) / α + σ ^ 2 / (2 * α ^ 2)) *
            gaussianPDFReal 0 1 ((p.2 - (p.1 - μ - σ ^ 2 / α)) / σ) else 0)) P ∧
      HasLaw (B + S) (volume.withDensity fun x ↦ ENNReal.ofReal
          (1 / α * Real.exp (-(x - μ) / α + σ ^ 2 / (2 * α ^ 2)) *
            cdf (gaussianReal 0 1) ((x - μ - σ ^ 2 / α) / σ))) P ∧
      (∀ᵐ x, condDistrib S (B + S) P x =
          (gaussianReal (x - μ - σ ^ 2 / α) (σ ^ 2).toNNReal)[|Ioi 0] ∧
        ∫ s, s ∂(condDistrib S (B + S) P x) =
          x - μ - σ ^ 2 / α + σ * inverseMillsRatio ((x - μ - σ ^ 2 / α) / σ)) ∧
      P[S | MeasurableSpace.comap (B + S) inferInstance] =ᵐ[P] (fun ω ↦
          B ω + S ω - μ - σ ^ 2 / α + σ * inverseMillsRatio ((B ω + S ω - μ - σ ^ 2 / α) / σ)) ∧
      (∀ x : ℝ, 0 < x - μ - σ ^ 2 / α + σ * inverseMillsRatio ((x - μ - σ ^ 2 / α) / σ)) ∧
      ∀ θ : ℝ, θ < 1 / α →
        cgf (B + S) P θ = μ * θ + σ ^ 2 * θ ^ 2 / 2 - Real.log (1 - α * θ) := by
  have hv := var_ne_zero hσ
  have hX : Measurable (B + S) := hBm.add hSm
  -- the law of `(B, S)`, and then of `(B + S, S)`
  have hpair : HasLaw (fun ω ↦ (B ω, S ω))
      ((gaussianReal μ (σ ^ 2).toNNReal).prod (expMeasure α⁻¹)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hB hS).1 hBS
  have hjoint : P.map (fun ω ↦ (B ω + S ω, S ω)) =
      volume.withDensity fun p : ℝ × ℝ ↦
        gaussianPDF μ (σ ^ 2).toNNReal (p.1 - p.2) * expDensity α p.2 := by
    have hcomp : (fun ω ↦ (B ω + S ω, S ω)) = shear ∘ fun ω ↦ (B ω, S ω) := rfl
    rw [hcomp, ← Measure.map_map shear.measurable (hBm.prodMk hSm), hpair.map_eq,
      gaussianReal_of_var_ne_zero _ hv, expMeasure_eq_withDensity,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_expDensity α),
      ← Measure.volume_eq_prod, map_withDensity_eq shear measurePreserving_shear]
    rfl
  have hjointAE : AEMeasurable (fun ω ↦ (B ω + S ω, S ω)) P := (hX.prodMk hSm).aemeasurable
  -- part 1
  have h1 : HasLaw (fun ω ↦ (B ω + S ω, S ω))
      (volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointDensity μ σ α p.1 p.2)) P := by
    refine ⟨hjointAE, ?_⟩
    rw [hjoint]
    congr 1
    funext p
    exact density_eq_jointDensity hσ hα μ p.1 p.2
  -- the factorization
  have hfac : P.map (fun ω ↦ (B ω + S ω, S ω)) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (margDensity μ σ α x)) ⊗ₘ
        signalKernel μ σ α := by
    rw [hjoint, ← withDensity_eq_compProd]
    congr 1
    funext p
    exact density_eq_mul hσ hα μ p.1 p.2
  have := isMarkovKernel_signalKernel (μ := μ) (α := α) hσ
  -- part 2
  have hmarg : P.map (B + S) =
      volume.withDensity fun x ↦ ENNReal.ofReal (margDensity μ σ α x) := by
    rw [← Measure.fst_map_prodMk (X := B + S) hX hSm]
    change (P.map fun ω ↦ (B ω + S ω, S ω)).fst = _
    rw [hfac, Measure.fst_compProd]
  have h2 : HasLaw (B + S)
      (volume.withDensity fun x ↦ ENNReal.ofReal (margDensity μ σ α x)) P :=
    ⟨hX.aemeasurable, hmarg⟩
  -- part 3: the conditional distribution
  have hcd : condDistrib S (B + S) P =ᵐ[P.map (B + S)] signalKernel μ σ α :=
    condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hSm.aemeasurable
      (by rw [hmarg]; exact hfac)
  have hac : (volume : Measure ℝ) ≪ P.map (B + S) := by
    rw [hmarg]
    exact withDensity_absolutelyContinuous'
      (measurable_margDensity μ σ α).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.2 (margDensity_pos hα x)).ne')
  have h3 : ∀ᵐ x, condDistrib S (B + S) P x =
        (gaussianReal (x - μ - σ ^ 2 / α) (σ ^ 2).toNNReal)[|Ioi 0] ∧
      ∫ s, s ∂(condDistrib S (B + S) P x) =
        x - μ - σ ^ 2 / α + σ * inverseMillsRatio ((x - μ - σ ^ 2 / α) / σ) := by
    filter_upwards [hac.ae_le hcd] with x hx
    rw [hx, signalKernel_apply_eq_cond hσ]
    exact ⟨rfl, integral_cond_gaussianReal_Ioi_zero hσ _⟩
  -- the conditional expectation
  have hSint : Integrable S P := hS.integrable_of_expMeasure (inv_pos.2 hα)
  have h4 : P[S | MeasurableSpace.comap (B + S) inferInstance] =ᵐ[P] (fun ω ↦
      B ω + S ω - μ - σ ^ 2 / α + σ * inverseMillsRatio ((B ω + S ω - μ - σ ^ 2 / α) / σ)) := by
    filter_upwards [condExp_ae_eq_integral_condDistrib' hX hSint,
      ae_of_ae_map hX.aemeasurable hcd] with ω hω1 hω2
    rw [hω1, hω2, signalKernel_apply_eq_cond hσ, integral_cond_gaussianReal_Ioi_zero hσ]
    rfl
  -- positivity
  have h5 : ∀ x : ℝ, 0 < x - μ - σ ^ 2 / α + σ * inverseMillsRatio ((x - μ - σ ^ 2 / α) / σ) :=
    fun x ↦ (integral_cond_gaussianReal_Ioi_zero hσ _) ▸
      integral_cond_gaussianReal_Ioi_zero_pos hσ _
  -- part 4: the cumulant generating function
  have h6 : ∀ θ : ℝ, θ < 1 / α →
      cgf (B + S) P θ = μ * θ + σ ^ 2 * θ ^ 2 / 2 - Real.log (1 - α * θ) := by
    intro θ hθ
    have hθ' : θ < α⁻¹ := by rwa [one_div] at hθ
    have hmgfS : mgf S P θ = α⁻¹ / (α⁻¹ - θ) := by
      rw [← mgf_id_map hS.aemeasurable, hS.map_eq]
      have h := mgf_gammaMeasure_of_lt one_pos (inv_pos.2 hα) hθ'
      rw [Real.rpow_one] at h
      exact h
    have hintB : Integrable (fun ω ↦ Real.exp (θ * B ω)) P :=
      mgf_pos_iff.1 (by rw [mgf_gaussianReal hB]; exact Real.exp_pos _)
    have hintS : Integrable (fun ω ↦ Real.exp (θ * S ω)) P :=
      mgf_pos_iff.1 (by rw [hmgfS]; exact div_pos (inv_pos.2 hα) (sub_pos.2 hθ'))
    rw [hBS.cgf_add hintB hintS, cgf_gaussianReal hB, cgf, hmgfS, coe_var]
    have hα' : α ≠ 0 := hα.ne'
    have h1' : 1 - α * θ ≠ 0 := by
      have : α * θ < 1 := by
        calc α * θ < α * α⁻¹ := mul_lt_mul_of_pos_left hθ' hα
          _ = 1 := mul_inv_cancel₀ hα'
      linarith
    have h2' : α⁻¹ - θ ≠ 0 := (sub_pos.2 hθ').ne'
    have : α⁻¹ / (α⁻¹ - θ) = (1 - α * θ)⁻¹ := by
      field_simp
    rw [this, Real.log_inv]
    ring
  exact ⟨h1, h2, h3, h4, h5, h6⟩

open MathlibExt.Probability MathlibExt.Probability.NormalExponential
open scoped Topology

/-- Let `σ > 0`, `α > 0`, and let `B` and `S` be independent random variables with `B` normal of
mean `μ` and variance `σ²` and `S` exponential of mean `α`. For every `x`, a real `s` satisfies
`s < 1/α` and `K'(s) = x`, for `K` the cumulant generating function of `B + S`, exactly when `s` is
the saddlepoint `t̂`; and the second-order tilted formula for that `K` at `t̂` equals
`densityApprox`. -/
theorem normexp_saddlepoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B S : Ω → ℝ} {μ σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hBm : Measurable B) (hSm : Measurable S)
    (hB : HasLaw B (gaussianReal μ (σ ^ 2).toNNReal) P) (hS : HasLaw S (expMeasure α⁻¹) P)
    (hBS : IndepFun B S P) (x : ℝ) :
    (∀ s, (s < 1 / α ∧ deriv (cgf (B + S) P) s = x) ↔ s = saddlepoint μ (σ ^ 2) α x) ∧
      secondOrderTilt (cgf (B + S) P) (saddlepoint μ (σ ^ 2) α x) x =
        densityApprox μ (σ ^ 2) α x := by
  have hv : 0 < σ ^ 2 := by positivity
  have hk := (normexp_convolution_density_posterior_mean hσ hα hBm hSm hB hS hBS).2.2.2.2.2
  have he {s : ℝ} (hs : s < 1 / α) : cgf (B + S) P =ᶠ[𝓝 s] cumulant μ (σ ^ 2) α := by
    filter_upwards [gt_mem_nhds hs] with u hu
    exact hk u hu
  constructor
  · intro s
    constructor
    · rintro ⟨hs, hx⟩
      exact (saddlepoint_iff μ x hv hα).mp ⟨hs, (he hs).deriv_eq.symm.trans hx⟩
    · rintro rfl
      have ht := (roots_straddle_pole μ x hv hα).1
      exact ⟨ht, (he ht).deriv_eq.trans (deriv_at_saddlepoint μ x hv hα)⟩
  · have h := he (roots_straddle_pole μ x hv hα).1
    simp only [densityApprox, secondOrderTilt, h.eq_of_nhds, h.iteratedDeriv_eq 2,
      h.iteratedDeriv_eq 3, h.iteratedDeriv_eq 4]

end Domains.Biology.Omics.NormexpBackgroundCorrection
