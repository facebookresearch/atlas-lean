/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ZeroInflatedNegativeBinomial
public import MathlibExt.Probability.Distributions.LogNormal
public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ConditionalProbability

import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Probability.Kernel.WithDensity

/-!
# Zero-inflated negative binomial likelihood of the scVI generative model

Single-cell variational inference (scVI) generates the count `x_{ng}` of gene `g` in cell `n`
with batch label `s_n` by the hierarchy

* `z_n ∼ N(0, I_d)` and `ℓ_n ∼ LogNormal(ℓ_μ(s_n), ℓ_σ²(s_n))`;
* `ρ_n = f_w(z_n, s_n)`, a vector of positive expression frequencies summing to one over genes,
  and `π_{ng} = f_h^g(z_n, s_n) ∈ [0, 1]`;
* `w_{ng} ∼ Gamma(shape θ_g, mean ρ_{ng})`, that is rate `θ_g / ρ_{ng}`, with gene-specific
  inverse dispersion `θ_g > 0`;
* `y_{ng} ∣ w_{ng} ∼ Poisson(ℓ_n w_{ng})` and an independent `h_{ng} ∼ Bernoulli(π_{ng})`;
* `x_{ng} = y_{ng}` when `h_{ng} = 0` and `x_{ng} = 0` when `h_{ng} = 1`.

Integrating out `w_{ng}`, `y_{ng}` and `h_{ng}` gives the closed-form likelihood: given
`(z_n, ℓ_n, s_n)` the counts are independent across genes, and `x_{ng}` follows the
zero-inflated negative binomial law with inflation `π_{ng}`, inverse dispersion `θ_g` and
negative-binomial mean `μ_{ng} = ℓ_n ρ_{ng}`:
`P(x = 0) = π + (1 - π) (θ / (θ + μ)) ^ θ` and, for `k ≥ 1`,
`P(x = k) = (1 - π) Γ(k + θ) / (Γ(θ) k!) (θ / (θ + μ)) ^ θ (μ / (θ + μ)) ^ k`.
The negative binomial component `y_{ng}` has mean `μ` and variance `μ + μ² / θ`, and given an
observed zero the inflation indicator is `1` with probability
`π / (π + (1 - π) (θ / (θ + μ)) ^ θ)`.

The one-gene results take explicit parameters `π ∈ [0, 1]`, `θ > 0`, `ρ > 0` and `ℓ ≥ 0`. The
cell-level results take a `Model` and a batch label; the main statement
`condDistrib_counts_ae_eq` identifies the regular conditional law of the count vector given
`(z_n, ℓ_n)` in the joint law of the whole hierarchy.

Source: R. Lopez, J. Regier, M. B. Cole, M. I. Jordan and N. Yosef, *Deep generative modeling
for single-cell transcriptomics*, Nature Methods 15 (2018), 1053–1058,
https://doi.org/10.1038/s41592-018-0229-2 (PMC6289068), Online Methods, sections "The scVI
probabilistic model" and "Fast inference via stochastic optimization".
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.ScVI

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

/-! ### One gene -/

/-- **Poisson count kernel of the scVI hierarchy.** At a scaling factor `ℓ` and a value `w` of the
Gamma variable, the count `y` is Poisson with mean `ℓ w`; a negative product, which the hierarchy
never produces (`ℓ ≥ 0`, `w ≥ 0`), is read as mean `0`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model": `y_{ng} ∼ Poisson(ℓ_n w_{ng})`. -/
def countKernel : Kernel (ℝ × ℝ) ℕ :=
  poissonMeasureKernel.comap (fun q => (q.1 * q.2).toNNReal)
    (measurable_fst.mul measurable_snd).real_toNNReal

/-- **Latent law of one gene in the scVI hierarchy.** For inflation probability `π ∈ [0, 1]`,
inverse dispersion `θ`, expression frequency `ρ` and scaling factor `ℓ`, the joint law of
`(h, w, y) ∈ Bool × ℝ × ℕ`: `h ∼ Bernoulli(π)` (`true` with probability `π`) independent of
`(w, y)`, where `w ∼ Gamma(shape θ, rate θ / ρ)` (mean `ρ` for `θ, ρ > 0`) and, given `w`,
`y ∼ Poisson(ℓ w)` (`countKernel`). It is a probability law for `θ > 0` and `ρ > 0`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model". -/
def geneLatentLaw (π : I) (θ ρ ℓ : ℝ) : Measure (Bool × ℝ × ℕ) :=
  (bernoulliMeasure true false π).prod (gammaMeasure θ (θ / ρ) ⊗ₘ countKernel.sectR ℓ)

/-- **Observed count of one gene.** The observation `x = y 1[h = 0]` of a latent triple
`(h, w, y)`: the count `y` when the inflation indicator `h` is `false`, and `0` when it is
`true`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model". -/
def observe (ω : Bool × ℝ × ℕ) : ℕ := if ω.1 then 0 else ω.2.2

/-- **The observation map is measurable.** -/
theorem measurable_observe : Measurable observe := by
  have h : observe = (fun z : Bool × ℕ => if z.1 then 0 else z.2) ∘ fun ω => (ω.1, ω.2.2) := rfl
  rw [h]
  exact (measurable_of_countable _).comp (measurable_fst.prodMk measurable_snd.snd)

instance : IsMarkovKernel countKernel := by unfold countKernel; infer_instance

/-- **The one-gene latent law is a probability law.** For `π ∈ [0, 1]`, `θ > 0`, `ρ > 0` and
every scaling factor `ℓ`, `geneLatentLaw π θ ρ ℓ` has total mass one. -/
theorem isProbabilityMeasure_geneLatentLaw (π : I) {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (ℓ : ℝ) : IsProbabilityMeasure (geneLatentLaw π θ ρ ℓ) := by
  have := isProbabilityMeasure_gammaMeasure hθ (div_pos hθ hρ)
  have : IsProbabilityMeasure (bernoulliMeasure true false π) := inferInstance
  have : IsProbabilityMeasure (gammaMeasure θ (θ / ρ) ⊗ₘ countKernel.sectR ℓ) := inferInstance
  unfold geneLatentLaw
  infer_instance

/-- The Poisson–Gamma integral in mean form:
`∫ e^{-ℓ w} (ℓ w)^k / k! dGamma(θ, θ/ρ)(w) = NB(k; θ, ℓ ρ)`. -/
private theorem integral_poisson_gamma {θ ρ ℓ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ)
    (k : ℕ) :
    ∫ w, Real.exp (-(ℓ * w)) * (ℓ * w) ^ k / k.factorial ∂gammaMeasure θ (θ / ρ) =
      negBinomialReal θ (ℓ * ρ) k := by
  have hβ : 0 < θ / ρ := div_pos hθ hρ
  have h := integral_pow_mul_exp_neg_mul_gammaMeasure (c := ℓ) hθ hβ (by positivity) k
  have hf : (fun w => Real.exp (-(ℓ * w)) * (ℓ * w) ^ k / k.factorial) =
      fun w => ℓ ^ k / k.factorial * (w ^ k * Real.exp (-(ℓ * w))) := by
    funext w; ring
  have ht : 0 < θ + ℓ * ρ := by positivity
  have h1 : θ / ρ + ℓ = (θ + ℓ * ρ) / ρ := by field_simp
  have h2 : θ / (θ + ℓ * ρ) = θ / ρ / ((θ + ℓ * ρ) / ρ) :=
    (div_div_div_cancel_right₀ hρ.ne' θ (θ + ℓ * ρ)).symm
  have h3 : ℓ * ρ / (θ + ℓ * ρ) = ℓ / ((θ + ℓ * ρ) / ρ) :=
    (div_div_eq_mul_div ℓ (θ + ℓ * ρ) ρ).symm
  have hq : 0 < (θ + ℓ * ρ) / ρ := div_pos ht hρ
  rw [hf, integral_const_mul, h, negBinomialReal, h1, h2, h3,
    Real.div_rpow hβ.le hq.le, Real.rpow_add hq, Real.rpow_natCast, div_pow]
  have : ((θ + ℓ * ρ) / ρ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  have : ((θ + ℓ * ρ) / ρ) ^ k ≠ 0 := (pow_pos hq _).ne'
  have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have : (θ + ρ * ℓ) ^ k ≠ 0 := (pow_pos (by positivity) _).ne'
  field_simp
  rw [div_pow, mul_pow]
  field_simp

/-- Integrating out the Gamma rate: the count `y` of the Gamma–Poisson pair is negative
binomial. -/
private theorem snd_gamma_compProd {θ ρ ℓ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ) :
    (gammaMeasure θ (θ / ρ) ⊗ₘ countKernel.sectR ℓ).map Prod.snd =
      negBinomialMeasure θ (ℓ * ρ) := by
  have := isProbabilityMeasure_gammaMeasure hθ (div_pos hθ hρ)
  change (gammaMeasure θ (θ / ρ) ⊗ₘ countKernel.sectR ℓ).snd = _
  rw [Measure.snd_compProd]
  refine Measure.ext_of_singleton fun k => ?_
  have hint : Integrable (fun w => Real.exp (-(ℓ * w)) * (ℓ * w) ^ k / k.factorial)
      (gammaMeasure θ (θ / ρ)) := by
    have h := (integrable_pow_mul_exp_neg_mul_gammaMeasure (c := ℓ) hθ (div_pos hθ hρ)
      (by positivity) k).const_mul (ℓ ^ k / k.factorial)
    refine h.congr (ae_of_all _ fun w => ?_)
    simp only
    ring
  have hnn : 0 ≤ᵐ[gammaMeasure θ (θ / ρ)]
      fun w => Real.exp (-(ℓ * w)) * (ℓ * w) ^ k / k.factorial := by
    filter_upwards [ae_nonneg_gammaMeasure θ (θ / ρ)] with w hw
    have : 0 ≤ ℓ * w := mul_nonneg hℓ hw
    positivity
  rw [Measure.bind_apply (measurableSet_singleton k) (Kernel.aemeasurable _),
    negBinomialMeasure_singleton, ← integral_poisson_gamma hθ hρ hℓ k,
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nonneg_gammaMeasure θ (θ / ρ)] with w hw
  rw [Kernel.sectR_apply, countKernel, Kernel.comap_apply, poissonMeasureKernel_apply,
    poissonMeasure_singleton, Real.coe_toNNReal _ (mul_nonneg hℓ hw)]

/-- **Negative binomial component of the scVI hierarchy.** For `π ∈ [0, 1]`, `θ > 0`, `ρ > 0`
and `ℓ ≥ 0`, integrating out the Gamma rate `w ∼ Gamma(shape θ, mean ρ)` of
`y ∣ w ∼ Poisson(ℓ w)` makes the count `y` of the latent triple `(h, w, y)` negative binomial
with size `θ` and mean `μ = ℓ ρ`:
`P(y = k) = Γ(k + θ) / (Γ(θ) k!) (θ / (θ + μ)) ^ θ (μ / (θ + μ)) ^ k` (`negBinomialMeasure`).
At `ℓ = 0` both sides are the point mass at `0`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model" and "Fast inference via stochastic optimization" (integrating out `w_{ng}`). -/
theorem geneLatentLaw_map_count (π : I) {θ ρ ℓ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) (hℓ : 0 ≤ ℓ) :
    (geneLatentLaw π θ ρ ℓ).map (fun ω => ω.2.2) = negBinomialMeasure θ (ℓ * ρ) := by
  have h : (fun ω : Bool × ℝ × ℕ => ω.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [h, ← Measure.map_map measurable_snd measurable_snd, geneLatentLaw, Measure.map_snd_prod,
    measure_univ, one_smul, snd_gamma_compProd hθ hρ hℓ]

/-- **Zero-inflated negative binomial law of one scVI count.** For inflation probability
`π ∈ [0, 1]`, inverse dispersion `θ > 0`, expression frequency `ρ > 0` and scaling factor
`ℓ ≥ 0`, integrating out `w`, `y` and `h` from the latent triple of `geneLatentLaw` gives the
observed count `x = y 1[h = 0]` the zero-inflated negative binomial law with inflation `π`, size
`θ` and negative-binomial mean `μ = ℓ ρ` (`zinbMeasure`): the mixture
`π δ₀ + (1 - π) NB(θ, μ)`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "Fast inference via
stochastic optimization": `p(x_{ng} ∣ z_n, ℓ_n, s_n)` is ZINB with mean `ℓ_n ρ_{ng}`, dispersion
`θ_g` and zero-inflation probability `f_h^g(z_n, s_n)`. -/
theorem geneLatentLaw_map_observe (π : I) {θ ρ ℓ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (hℓ : 0 ≤ ℓ) : (geneLatentLaw π θ ρ ℓ).map observe = zinbMeasure π θ (ℓ * ρ) := by
  have h : observe = (fun z : Bool × ℕ => if z.1 then 0 else z.2) ∘ Prod.map id Prod.snd := rfl
  rw [h, ← Measure.map_map (measurable_of_countable _) (measurable_id.prodMap measurable_snd),
    geneLatentLaw, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
    snd_gamma_compProd hθ hρ hℓ]
  rfl

/-- **Zero mass of one scVI count.** For `π ∈ [0, 1]`, `θ > 0`, `ρ > 0`, `ℓ ≥ 0` and
`μ = ℓ ρ`, the observed count `x = y 1[h = 0]` is zero with probability
`P(x = 0) = π + (1 - π) (θ / (θ + μ)) ^ θ`: inflation, or no inflation and a negative binomial
zero.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model" and "Fast inference via stochastic optimization". -/
theorem geneLatentLaw_real_observe_zero (π : I) {θ ρ ℓ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (hℓ : 0 ≤ ℓ) :
    (geneLatentLaw π θ ρ ℓ).real (observe ⁻¹' {0}) =
      π + (1 - π) * (θ / (θ + ℓ * ρ)) ^ θ := by
  rw [← map_measureReal_apply measurable_observe (measurableSet_singleton 0),
    geneLatentLaw_map_observe π hθ hρ hℓ, zinbMeasure_real_zero π hθ (by positivity)]

/-- **Positive-count mass of one scVI count.** For `π ∈ [0, 1]`, `θ > 0`, `ρ > 0`, `ℓ ≥ 0`,
`μ = ℓ ρ` and a count `k ≥ 1`, the observed count `x = y 1[h = 0]` equals `k` with probability
`P(x = k) = (1 - π) Γ(k + θ) / (Γ(θ) k!) (θ / (θ + μ)) ^ θ (μ / (θ + μ)) ^ k`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model" and "Fast inference via stochastic optimization". -/
theorem geneLatentLaw_real_observe_of_ne_zero (π : I) {θ ρ ℓ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (hℓ : 0 ≤ ℓ) {k : ℕ} (hk : k ≠ 0) :
    (geneLatentLaw π θ ρ ℓ).real (observe ⁻¹' {k}) =
      (1 - π) * (Real.Gamma (k + θ) / (Real.Gamma θ * k.factorial)) *
        (θ / (θ + ℓ * ρ)) ^ θ * (ℓ * ρ / (θ + ℓ * ρ)) ^ k := by
  have hμ : 0 ≤ ℓ * ρ := by positivity
  rw [← map_measureReal_apply measurable_observe (measurableSet_singleton k),
    geneLatentLaw_map_observe π hθ hρ hℓ, zinbMeasure_real_singleton π hθ hμ,
    ite_eq_right hk, zero_add, ← negBinomialMeasure_real_singleton hθ hμ,
    negBinomialMeasure_real_singleton_eq_gamma hθ hμ, Real.Gamma_nat_eq_factorial, add_comm θ]
  ring

/-- **Mean of the negative binomial component.** For `π ∈ [0, 1]`, `θ > 0`, `ρ > 0` and
`ℓ ≥ 0`, the count `y` of the latent triple `(h, w, y)` has mean `E[y] = ℓ ρ`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "Fast inference via
stochastic optimization" (mean `ℓ_n ρ_{ng}`). -/
theorem integral_count_geneLatentLaw (π : I) {θ ρ ℓ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (hℓ : 0 ≤ ℓ) : ∫ ω, (ω.2.2 : ℝ) ∂geneLatentLaw π θ ρ ℓ = ℓ * ρ := by
  rw [← integral_map (f := fun k : ℕ => (k : ℝ)) (by fun_prop)
    (measurable_of_countable _).aestronglyMeasurable, geneLatentLaw_map_count π hθ hρ hℓ,
    integral_negBinomialMeasure hθ (by positivity)]

/-- **Variance of the negative binomial component.** For `π ∈ [0, 1]`, `θ > 0`, `ρ > 0`,
`ℓ ≥ 0` and `μ = ℓ ρ`, the count `y` of the latent triple `(h, w, y)` has variance
`Var[y] = μ + μ² / θ`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model" (`θ_g` the inverse dispersion). -/
theorem variance_count_geneLatentLaw (π : I) {θ ρ ℓ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (hℓ : 0 ≤ ℓ) :
    variance (fun ω : Bool × ℝ × ℕ => (ω.2.2 : ℝ)) (geneLatentLaw π θ ρ ℓ) =
      ℓ * ρ + (ℓ * ρ) ^ 2 / θ := by
  have hμ : 0 ≤ ℓ * ρ := by positivity
  have h : (fun ω : Bool × ℝ × ℕ => (ω.2.2 : ℝ)) = (fun k : ℕ => (k : ℝ)) ∘ fun ω => ω.2.2 :=
    rfl
  rw [h, ← variance_map (measurable_of_countable _).aemeasurable (by fun_prop),
    geneLatentLaw_map_count π hθ hρ hℓ, ← zinbMeasure_no_dropout hθ hμ,
    variance_zinbMeasure 0 hθ hμ]
  simp

/-- **Posterior probability that an observed zero is an inflation zero.** For `π ∈ [0, 1]`,
`θ > 0`, `ρ > 0`, `ℓ ≥ 0` and `μ = ℓ ρ`, conditioning the latent triple `(h, w, y)` on the
observed count `x = y 1[h = 0]` being `0` gives the inflation indicator `h = 1` (`true`)
probability `π / (π + (1 - π) (θ / (θ + μ)) ^ θ)`; the denominator is `P(x = 0)`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model", and Results (zero entries explained by the negative binomial component rather than the
Bernoulli inflation). -/
theorem geneLatentLaw_cond_inflation (π : I) {θ ρ ℓ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (hℓ : 0 ≤ ℓ) :
    (geneLatentLaw π θ ρ ℓ)[|observe ⁻¹' {0}].real {ω | ω.1 = true} =
      π / (π + (1 - π) * (θ / (θ + ℓ * ρ)) ^ θ) := by
  have := isProbabilityMeasure_gammaMeasure hθ (div_pos hθ hρ)
  have hs : MeasurableSet (observe ⁻¹' {0}) := measurable_observe (measurableSet_singleton 0)
  have hsub : {ω : Bool × ℝ × ℕ | ω.1 = true} ⊆ observe ⁻¹' {0} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω
    simp [observe, hω]
  have ht : {ω : Bool × ℝ × ℕ | ω.1 = true} = {true} ×ˢ Set.univ := by ext ω; simp
  have htrue : (geneLatentLaw π θ ρ ℓ).real {ω | ω.1 = true} = π := by
    rw [ht, geneLatentLaw, measureReal_prod_prod, probReal_univ, mul_one,
      bernoulliMeasure_real_apply_of_mem_of_notMem π (measurableSet_singleton true) rfl
        (by simp)]
  rw [measureReal_def, cond_apply hs, Set.inter_eq_right.2 hsub, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, htrue,
    geneLatentLaw_real_observe_zero π hθ hρ hℓ]
  exact (div_eq_inv_mul _ _).symm

/-! ### Measurability of the one-gene latent law in its parameters -/

private theorem measurable_bernoulliMeasure :
    Measurable fun p : I => bernoulliMeasure true false p := by
  refine Measure.measurable_of_measurable_coe _ fun t _ => ?_
  simp only [bernoulliMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have h : Measurable fun p : I => unitInterval.toNNReal p :=
    (measurable_subtype_coe.subtype_mk : Measurable fun p : I => (⟨p, p.2.1⟩ : ℝ≥0))
  have h' : Measurable fun p : I => unitInterval.toNNReal (σ p) :=
    h.comp unitInterval.continuous_symm.measurable
  exact ((measurable_coe_nnreal_ennreal.comp h).mul_const _).add
    ((measurable_coe_nnreal_ennreal.comp h').mul_const _)

private def inflationKernel : Kernel I Bool := ⟨_, measurable_bernoulliMeasure⟩

private instance : IsMarkovKernel inflationKernel :=
  ⟨fun p => inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false p))⟩

private theorem measurable_gammaPDF_mean (θ : ℝ) :
    Measurable (Function.uncurry fun ρ x : ℝ => gammaPDF θ (θ / ρ) x) := by
  unfold Function.uncurry gammaPDF gammaPDFReal
  refine Measurable.ennreal_ofReal (Measurable.ite (measurableSet_le measurable_const
    measurable_snd) ?_ measurable_const)
  fun_prop

private def gammaMeanKernel (θ : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume) fun ρ x => gammaPDF θ (θ / ρ) x

private instance (θ : ℝ) : IsSFiniteKernel (gammaMeanKernel θ) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top

private theorem gammaMeanKernel_apply (θ ρ : ℝ) :
    gammaMeanKernel θ ρ = gammaMeasure θ (θ / ρ) := by
  rw [gammaMeanKernel, Kernel.withDensity_apply _ (measurable_gammaPDF_mean θ),
    Kernel.const_apply]
  rfl

private def geneKernel (θ : ℝ) : Kernel (I × ℝ × ℝ) (Bool × ℝ × ℕ) :=
  inflationKernel.comap Prod.fst measurable_fst ×ₖ
    ((gammaMeanKernel θ).comap (fun q => q.2.1) measurable_snd.fst ⊗ₖ
      countKernel.comap (fun a => (a.1.2.2, a.2)) (measurable_fst.snd.snd.prodMk measurable_snd))

private theorem geneKernel_apply (θ : ℝ) (π : I) (ρ ℓ : ℝ) :
    geneKernel θ (π, ρ, ℓ) = geneLatentLaw π θ ρ ℓ := by
  have : SFinite (gammaMeasure θ (θ / ρ)) := by unfold gammaMeasure; infer_instance
  rw [geneKernel, Kernel.prod_apply, geneLatentLaw]
  congr 1
  ext t ht
  rw [Kernel.compProd_apply ht, Measure.compProd_apply ht, Kernel.comap_apply,
    gammaMeanKernel_apply]
  rfl

/-- A family of finite products of probability laws, each measurable in the parameter, is
measurable in the parameter. -/
private theorem measurable_measure_pi {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → α → Measure (X i))
    [∀ i a, IsProbabilityMeasure (μ i a)] (hμ : ∀ i, Measurable (μ i)) :
    Measurable fun a => Measure.pi fun i => μ i a := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi ?_
  rintro _ ⟨t, ht, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_coe (ht i (Set.mem_univ i))).comp (hμ i)

/-! ### One cell -/

/-- **The scVI generative model.** Parameters of single-cell variational inference for `d`
latent dimensions, batch labels in `S` and a finite set `ι` of genes: the decoder
`freq z s g = f_w^g(z, s)` of expression frequencies, positive and summing to one over genes
(a softmax output); the decoder `dropout z s g = f_h^g(z, s) ∈ [0, 1]` of inflation
probabilities; positive gene-specific inverse dispersions `invDisp g = θ_g`; and for each batch
`s` the log-mean `libLogMean s = ℓ_μ` and log-variance `libLogVar s = ℓ_σ²` of the log-normal
prior of the scaling factor `ℓ_n`. Both decoders are measurable in the latent state, as
neural networks are.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model". -/
structure Model (d : ℕ) (S ι : Type*) [Fintype ι] where
  /-- Expression frequencies `ρ_{ng} = f_w^g(z_n, s_n)`. -/
  freq : (Fin d → ℝ) → S → ι → ℝ
  /-- Inflation probabilities `π_{ng} = f_h^g(z_n, s_n)`. -/
  dropout : (Fin d → ℝ) → S → ι → I
  /-- Gene-specific inverse dispersions `θ_g`. -/
  invDisp : ι → ℝ
  /-- Batch-specific log-mean `ℓ_μ` of the scaling factor. -/
  libLogMean : S → ℝ
  /-- Batch-specific log-variance `ℓ_σ²` of the scaling factor. -/
  libLogVar : S → ℝ≥0
  /-- Expression frequencies are positive. -/
  freq_pos : ∀ z s g, 0 < freq z s g
  /-- Expression frequencies sum to one over genes. -/
  sum_freq : ∀ z s, ∑ g, freq z s g = 1
  /-- Inverse dispersions are positive. -/
  invDisp_pos : ∀ g, 0 < invDisp g
  /-- Each expression frequency is measurable in the latent state. -/
  measurable_freq : ∀ s g, Measurable fun z => freq z s g
  /-- Each inflation probability is measurable in the latent state. -/
  measurable_dropout : ∀ s g, Measurable fun z => dropout z s g

namespace Model

variable {d : ℕ} {S ι : Type*} [Fintype ι]

/-- **Measurability of the conditional latent law of one scVI cell.** For batch `s`, the
product over genes of `geneLatentLaw (f_h^g(z, s)) θ_g (f_w^g(z, s)) ℓ` depends measurably on the
latent state and scaling factor `(z, ℓ)`. -/
theorem measurable_latentLaw (M : Model d S ι) (s : S) :
    Measurable fun zl : (Fin d → ℝ) × ℝ => Measure.pi fun g =>
      geneLatentLaw (M.dropout zl.1 s g) (M.invDisp g) (M.freq zl.1 s g) zl.2 := by
  have hp (g : ι) (zl : (Fin d → ℝ) × ℝ) :
      IsProbabilityMeasure (geneLatentLaw (M.dropout zl.1 s g) (M.invDisp g) (M.freq zl.1 s g)
        zl.2) :=
    isProbabilityMeasure_geneLatentLaw _ (M.invDisp_pos g) (M.freq_pos _ _ _) _
  refine measurable_measure_pi (fun g (zl : (Fin d → ℝ) × ℝ) =>
    geneLatentLaw (M.dropout zl.1 s g) (M.invDisp g) (M.freq zl.1 s g) zl.2) fun g => ?_
  have h : (fun zl : (Fin d → ℝ) × ℝ => geneLatentLaw (M.dropout zl.1 s g) (M.invDisp g)
      (M.freq zl.1 s g) zl.2) =
      fun zl => geneKernel (M.invDisp g) (M.dropout zl.1 s g, M.freq zl.1 s g, zl.2) :=
    funext fun zl => (geneKernel_apply _ _ _ _).symm
  rw [h]
  exact (geneKernel _).measurable.comp (((M.measurable_dropout s g).comp measurable_fst).prodMk
    (((M.measurable_freq s g).comp measurable_fst).prodMk measurable_snd))

/-- **Conditional latent law of one scVI cell.** Given the latent state `z`, the scaling factor
`ℓ` and the batch `s`, the latent triples `(h_g, w_g, y_g)` of the genes are independent, gene
`g` following `geneLatentLaw` with inflation `π_g = dropout z s g`, inverse dispersion `θ_g`,
frequency `ρ_g = freq z s g` and scaling factor `ℓ`. As a Markov kernel in `(z, ℓ)`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model". -/
def latentKernel (M : Model d S ι) (s : S) : Kernel ((Fin d → ℝ) × ℝ) (ι → Bool × ℝ × ℕ) where
  toFun zl := Measure.pi fun g =>
    geneLatentLaw (M.dropout zl.1 s g) (M.invDisp g) (M.freq zl.1 s g) zl.2
  measurable' := M.measurable_latentLaw s

instance (M : Model d S ι) (s : S) : IsMarkovKernel (M.latentKernel s) :=
  ⟨fun zl => by
    have (g : ι) := isProbabilityMeasure_geneLatentLaw (M.dropout zl.1 s g) (M.invDisp_pos g)
      (M.freq_pos zl.1 s g) zl.2
    exact inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

/-- **Prior of the latent state and scaling factor of one scVI cell.** For batch `s`, the law
of `(z, ℓ)`: `z ∼ N(0, I_d)`, the product of `d` standard normal laws, independent of
`ℓ ∼ LogNormal(ℓ_μ, ℓ_σ²)` with the log-mean and log-variance of batch `s`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model". -/
def latentPrior (M : Model d S ι) (s : S) : Measure ((Fin d → ℝ) × ℝ) :=
  (Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
    (logNormalMeasure (M.libLogMean s) (M.libLogVar s))

instance (M : Model d S ι) (s : S) : IsProbabilityMeasure (M.latentPrior s) := by
  unfold latentPrior
  infer_instance

/-- **Joint law of the scVI hierarchy for one cell.** For batch `s`, the law of
`((z, ℓ), (h_g, w_g, y_g)_g)`: `(z, ℓ)` from `latentPrior`, then the latent triples of all genes
from `latentKernel`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model". -/
def cellLaw (M : Model d S ι) (s : S) :
    Measure (((Fin d → ℝ) × ℝ) × (ι → Bool × ℝ × ℕ)) :=
  M.latentPrior s ⊗ₘ M.latentKernel s

instance (M : Model d S ι) (s : S) : IsProbabilityMeasure (M.cellLaw s) := by
  unfold cellLaw
  infer_instance

end Model

/-- **Observed count vector of one scVI cell.** The counts `x_g = y_g 1[h_g = 0]` of the genes,
read off their latent triples (`observe`). -/
def counts {ι : Type*} (ω : ι → Bool × ℝ × ℕ) : ι → ℕ := fun g => observe (ω g)

/-- **The observed count vector is measurable in the latent triples.** -/
theorem measurable_counts {ι : Type*} : Measurable (counts (ι := ι)) :=
  measurable_pi_iff.2 fun g => measurable_observe.comp (measurable_pi_apply g)

namespace Model

variable {d : ℕ} {S ι : Type*} [Fintype ι]

/-- **Closed-form scVI likelihood of one cell.** For batch `s`, latent state `z` and scaling
factor `ℓ`, the product over genes of the zero-inflated negative binomial laws with inflation
`π_g = dropout z s g`, inverse dispersion `θ_g` and mean `μ_g = ℓ ρ_g`, `ρ_g = freq z s g`:
the law `p(x ∣ z, ℓ, s)` of a count vector under which the genes are independent; it is a
probability law for `ℓ ≥ 0`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "Fast inference via
stochastic optimization". -/
def zinbLikelihood (M : Model d S ι) (s : S) (zl : (Fin d → ℝ) × ℝ) : Measure (ι → ℕ) :=
  Measure.pi fun g => zinbMeasure (M.dropout zl.1 s g) (M.invDisp g) (zl.2 * M.freq zl.1 s g)

/-- **Integrating out the latent triples of one scVI cell.** For batch `s`, latent state `z` and
scaling factor `ℓ ≥ 0`, the observed count vector `x_g = y_g 1[h_g = 0]` of the conditional
latent law `latentKernel` has the closed-form likelihood `zinbLikelihood`: the genes are
independent and gene `g` is zero-inflated negative binomial with inflation `π_g`, inverse
dispersion `θ_g` and mean `ℓ ρ_g`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model" and "Fast inference via stochastic optimization". -/
theorem latentKernel_map_counts (M : Model d S ι) (s : S) (z : Fin d → ℝ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) : (M.latentKernel s (z, ℓ)).map counts = M.zinbLikelihood s (z, ℓ) := by
  have (g : ι) := isProbabilityMeasure_geneLatentLaw (M.dropout z s g) (M.invDisp_pos g)
    (M.freq_pos z s g) ℓ
  change (Measure.pi fun g => geneLatentLaw (M.dropout z s g) (M.invDisp g) (M.freq z s g)
    ℓ).map (fun ω g => observe (ω g)) = _
  rw [Measure.pi_map_pi fun g => measurable_observe.aemeasurable]
  simp_rw [geneLatentLaw_map_observe _ (M.invDisp_pos _) (M.freq_pos _ _ _) hℓ]
  rfl

/-- **Mass of a count vector under the scVI likelihood.** For batch `s`, latent state `z`,
scaling factor `ℓ ≥ 0` and a count vector `x`, `p(x ∣ z, ℓ, s)` is the product over genes of
`(if x_g = 0 then π_g else 0) + (1 - π_g) NB(x_g; θ_g, ℓ ρ_g)`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "Fast inference via
stochastic optimization". -/
theorem zinbLikelihood_real_singleton (M : Model d S ι) (s : S) (z : Fin d → ℝ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (x : ι → ℕ) :
    (M.zinbLikelihood s (z, ℓ)).real {x} =
      ∏ g, ((if x g = 0 then (M.dropout z s g : ℝ) else 0) +
        (1 - (M.dropout z s g : ℝ)) *
          negBinomialReal (M.invDisp g) (ℓ * M.freq z s g) (x g)) := by
  have (g : ι) := isProbabilityMeasure_zinbMeasure (M.dropout z s g) (M.invDisp_pos g)
    (mul_nonneg hℓ (M.freq_pos z s g).le)
  rw [zinbLikelihood, measureReal_def, ← Set.univ_pi_singleton x, Measure.pi_pi,
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun g _ => zinbMeasure_real_singleton _ (M.invDisp_pos g)
    (mul_nonneg hℓ (M.freq_pos z s g).le) (x g)

/-- **Gene counts are independent under the scVI likelihood.** For batch `s`, latent state `z`
and scaling factor `ℓ ≥ 0`, the coordinates `x ↦ x_g` are mutually independent under
`p(x ∣ z, ℓ, s)`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model" (each expression value is drawn independently). -/
theorem iIndepFun_zinbLikelihood (M : Model d S ι) (s : S) (z : Fin d → ℝ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) : iIndepFun (fun g (x : ι → ℕ) => x g) (M.zinbLikelihood s (z, ℓ)) := by
  have (g : ι) := isProbabilityMeasure_zinbMeasure (M.dropout z s g) (M.invDisp_pos g)
    (mul_nonneg hℓ (M.freq_pos z s g).le)
  exact iIndepFun_pi (X := fun _ k => k) fun g => measurable_id.aemeasurable

private theorem ae_lib_pos (M : Model d S ι) (s : S) : ∀ᵐ zl ∂M.latentPrior s, 0 < zl.2 := by
  rw [ae_iff]
  have h : {zl : (Fin d → ℝ) × ℝ | ¬0 < zl.2} = Set.univ ×ˢ Set.Iic 0 := by
    ext zl
    simp
  rw [h, latentPrior, Measure.prod_prod, logNormalMeasure_Iic_zero, mul_zero]

/-- **The scVI count vector given the latent state is independent zero-inflated negative
binomial.** In the joint law `cellLaw` of the scVI hierarchy for batch `s`
(`z ∼ N(0, I_d)`, `ℓ ∼ LogNormal(ℓ_μ, ℓ_σ²)`, `ρ = f_w(z, s)`, `w_g ∼ Gamma(shape θ_g,
mean ρ_g)`, `y_g ∣ w_g ∼ Poisson(ℓ w_g)`, `h_g ∼ Bernoulli(f_h^g(z, s))`, `x_g = y_g 1[h_g = 0]`),
the regular conditional law of the count vector `x` given `(z, ℓ)` is, for almost every
`(z, ℓ)` under the prior, the closed-form likelihood `zinbLikelihood`: the genes are
independent and `x_g` is zero-inflated negative binomial with inflation `f_h^g(z, s)`, inverse
dispersion `θ_g` and mean `ℓ ρ_g`.
Source: Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell
transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic
model" and "Fast inference via stochastic optimization". -/
theorem condDistrib_counts_ae_eq (M : Model d S ι) (s : S) :
    ∀ᵐ zl ∂M.latentPrior s,
      condDistrib (fun ω => counts ω.2) Prod.fst (M.cellLaw s) zl = M.zinbLikelihood s zl := by
  have hY : Measurable fun ω : ((Fin d → ℝ) × ℝ) × (ι → Bool × ℝ × ℕ) => counts ω.2 :=
    measurable_counts.comp measurable_snd
  have hfst : (M.cellLaw s).map Prod.fst = M.latentPrior s :=
    Measure.fst_compProd (M.latentPrior s) (M.latentKernel s)
  have hκ : (M.cellLaw s).map (fun ω => (ω.1, counts ω.2)) =
      (M.cellLaw s).map Prod.fst ⊗ₘ (M.latentKernel s).map counts := by
    rw [hfst, Measure.compProd_map measurable_counts]
    rfl
  have h := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst hY hκ
  rw [hfst] at h
  filter_upwards [h, M.ae_lib_pos s] with zl h1 h2
  rw [h1, Kernel.map_apply _ measurable_counts]
  exact M.latentKernel_map_counts s zl.1 h2.le

end Model

end Domains.Biology.Omics.ScVI
