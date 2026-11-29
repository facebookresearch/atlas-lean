/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteMixtureMoments
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Probability.ControlVariate
import MathlibExt.Probability.MonteCarloRate

/-!
# Bühlmann credibility

One latent risk class governs the entire sample. The target is its mean claim, and the
predictor is affine in the sample mean, centered at the portfolio mean. Its squared error
trades off between-class variation against within-class sampling noise.

Hans Bühlmann, [*Experience Rating and Credibility*](https://doi.org/10.1017/S0515036100008989),
ASTIN Bulletin 4 (1967), 199–207. Section 4 (p. 204) specifies sampling within a fixed risk;
§5 (pp. 205–207) derives the centered predictor, its quadratic risk and the coefficient
`n / (n + k)` with `k = v / a` for `a > 0`. Here `a` is the variance of the class mean, not the
paper's intercept, and `v` is the expected within-class variance. We specialize the calculation
to finite laws.
The limit and zero-variance cases are deductions. The limit concerns the coefficient alone;
the affine predictor need not be the posterior mean.
-/

@[expose] public section

namespace Domains.Economics.Actuarial.Buhlmann

open Filter MeasureTheory ProbabilityTheory MathlibExt.Probability
open FiniteMixture
open scoped Topology

/-- Weight on the sample mean for `n` claims, between-class variance `a`, and expected
within-class variance `v`. Only a positive denominator identifies a unique optimal weight. -/
noncomputable def credibilityFactor (a v : ℝ) (n : ℕ) : ℝ := n * a / (n * a + v)

/-- For fixed between-class variance `a > 0` and expected within-class variance `v ≥ 0`,
the Bühlmann credibility factor tends to one as the sample size grows. -/
theorem tendsto_credibilityFactor {a v : ℝ} (ha : 0 < a) (_hv : 0 ≤ v) :
    Tendsto (credibilityFactor a v) atTop (𝓝 1) := by
  unfold credibilityFactor
  simpa only [zero_add, div_self ha.ne', mul_comm a, add_comm v] using
    tendsto_add_mul_div_add_mul_atTop_nhds 0 v a ha.ne'

/-- With no between-class variation the factor vanishes for every sample size. This algebraic
identity does not select a minimizer when both variance components vanish. -/
@[simp] theorem credibilityFactor_zero_between (v : ℝ) (n : ℕ) :
    credibilityFactor 0 v n = 0 := by simp [credibilityFactor]

variable {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]

/-- The mean of a claim `f` in risk class `θ`, taken under that class's law. -/
noncomputable def classMean (ν : Θ → Measure S) (f : S → ℝ) (θ : Θ) : ℝ := ∫ s, f s ∂ν θ

/-- The arithmetic mean of the `n` observed claims; used for positive sample sizes. -/
noncomputable def sampleMean (f : S → ℝ) {n : ℕ} (x : Fin n → S) : ℝ := (∑ i, f (x i)) / n

variable [Finite Θ] [Finite S] [MeasurableSingletonClass Θ] [MeasurableSingletonClass S]
variable (μ : Measure Θ) [IsProbabilityMeasure μ] (ν : Θ → Measure S)
variable [∀ θ, IsProbabilityMeasure (ν θ)] (f : S → ℝ) (n : ℕ)

local notation "P" => μ ⊗ₘ sampleKernel n ν
local notation "m₀" => ∫ θ, classMean ν f θ ∂μ
local notation "M" => (fun z : Θ × (Fin n → S) ↦ classMean ν f (Prod.fst z))
local notation "B" => (fun z : Θ × (Fin n → S) ↦ sampleMean f (Prod.snd z))

/-- Expected squared error for predicting the latent mean by `m₀ + b (B − m₀)`, where `m₀`
is the portfolio mean and `B` averages claims from a single shared risk class. -/
noncomputable def centeredRisk (b : ℝ) : ℝ := ∫ z, (m₀ + b * (B z - m₀) - M z) ^ 2 ∂P

/-- The latent class mean and the sample mean both have expectation equal to the portfolio
mean. The coordinates need only have the common component law for this first-moment step. -/
theorem integral_means (hn : 0 < n) : (∫ z, M z ∂P) = m₀ ∧ (∫ z, B z ∂P) = m₀ := by
  have hfst : MeasurePreserving Prod.fst P μ := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  refine ⟨hfst.hasLaw.integral_comp (f := classMean ν f) .of_discrete, ?_⟩
  rw [Measure.integral_compProd (Integrable.of_finite : Integrable B P)]
  apply integral_congr_ae
  refine .of_forall fun θ ↦ ?_
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcoord (i : Fin n) := (measurePreserving_eval (fun _ : Fin n ↦ ν θ) i).hasLaw.integral_comp
    (f := f) .of_discrete
  change (∫ x, sampleMean f x ∂Measure.pi fun _ : Fin n ↦ ν θ) = ∫ s, f s ∂ν θ
  simpa only [sampleMean, Fintype.card_fin] using
    integral_sample_mean (X := fun (i : Fin n) (x : Fin n → S) ↦ f (x i))
      (fun _ ↦ Integrable.of_finite) hcoord

/-- The squared prediction error is integrable under the joint law, including when some
classes or samples have zero probability. -/
theorem integrable_squaredError (b : ℝ) :
    Integrable (fun z ↦ (m₀ + b * (B z - m₀) - M z) ^ 2) P := Integrable.of_finite

private theorem risk_eq_variance (hn : 0 < n) (b : ℝ) :
    centeredRisk μ ν f n b = variance (ControlVariate.adjusted M B m₀ b) P := by
  obtain ⟨hM, hB⟩ := integral_means μ ν f n hn
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
    ControlVariate.integral_adjusted Integrable.of_finite Integrable.of_finite hB, hM]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  dsimp only [ControlVariate.adjusted]
  ring

local notation "VHM" => variance (classMean ν f) μ
local notation "EPV" => ∫ θ, variance f (ν θ) ∂μ

/-- For any real slope, the centered risk is the sum of the squared shrinkage error
weighted by the variance of the class mean and the sampling error weighted by the expected
within-class variance divided by sample size. -/
theorem centeredRisk_eq (hn : 0 < n) (b : ℝ) :
    centeredRisk μ ν f n b = VHM * (1 - b) ^ 2 + (EPV / n) * b ^ 2 := by
  have hfst : MeasurePreserving Prod.fst P μ := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  obtain ⟨hcov, hvar⟩ : covariance M B P = VHM ∧ variance B P = VHM + EPV / n :=
    buhlmann_moments μ ν f n hn
  rw [risk_eq_variance μ ν f n hn, ControlVariate.variance_adjusted .of_discrete .of_discrete,
    hcov, hvar, hfst.variance_fun_comp (f := classMean ν f) Measurable.of_discrete.aemeasurable]
  change VHM - 2 * b * VHM + b ^ 2 * (VHM + EPV / n) = _
  ring

private theorem factor_eq_ratio {a v : ℝ} {n : ℕ} (hn : 0 < n) :
    credibilityFactor a v n = a / (a + v / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd : a + v / n = (n * a + v) / n := by
    rw [add_div, mul_div_cancel_left₀ _ hn']
  rw [credibilityFactor, hd, div_div_eq_mul_div, mul_comm a]

/-- When the sample mean has positive variance, the excess squared prediction error is its
variance times the squared distance from the credibility factor. -/
theorem centeredRisk_sub_optimal (hn : 0 < n) (h : 0 < VHM + EPV / n) (b : ℝ) :
    let Z := credibilityFactor VHM EPV n
    centeredRisk μ ν f n b - centeredRisk μ ν f n Z = (VHM + EPV / n) * (b - Z) ^ 2 := by
  dsimp only
  obtain ⟨hcov, hvar⟩ : covariance M B P = VHM ∧ variance B P = VHM + EPV / n :=
    buhlmann_moments μ ν f n hn
  have hpos := hvar.symm ▸ h
  have hZ : credibilityFactor VHM EPV n = covariance M B P / variance B P := by
    rw [hcov, hvar, factor_eq_ratio hn]
  rw [risk_eq_variance μ ν f n hn, risk_eq_variance μ ν f n hn, hZ,
    ControlVariate.variance_adjusted_optimal .of_discrete .of_discrete hpos,
    ControlVariate.variance_adjusted_eq_min_add_sq .of_discrete .of_discrete hpos, ← hvar]
  ring

/-- For positive sample-mean variance, a real slope minimizes the actual centered risk over
all real slopes if and only if it is the Bühlmann credibility factor. -/
theorem isMinOn_centeredRisk_iff (hn : 0 < n) (h : 0 < VHM + EPV / n) (b : ℝ) :
    IsMinOn (centeredRisk μ ν f n) Set.univ b ↔ b = credibilityFactor VHM EPV n := by
  obtain ⟨hcov, hvar⟩ : covariance M B P = VHM ∧ variance B P = VHM + EPV / n :=
    buhlmann_moments μ ν f n hn
  have hr := funext (risk_eq_variance μ ν f n hn)
  rw [hr, ControlVariate.isMinOn_variance_adjusted_iff .of_discrete .of_discrete (hvar.symm ▸ h),
    hcov, hvar, factor_eq_ratio hn]

/-- With zero between-class variance and positive within-class variance, the only optimal
slope is zero: experience receives no weight. -/
theorem isMinOn_centeredRisk_zero_between (hn : 0 < n) (ha : VHM = 0) (hv : 0 < EPV) (b : ℝ) :
    IsMinOn (centeredRisk μ ν f n) Set.univ b ↔ b = 0 := by
  have h : 0 < VHM + EPV / n := by rw [ha, zero_add]; exact div_pos hv (Nat.cast_pos.mpr hn)
  rw [isMinOn_centeredRisk_iff μ ν f n hn h, ha, credibilityFactor_zero_between]

/-- With positive between-class variance and zero within-class variance, the only optimal
slope is one: the observed sample mean receives full weight. -/
theorem isMinOn_centeredRisk_zero_within (hn : 0 < n) (ha : 0 < VHM) (hv : EPV = 0) (b : ℝ) :
    IsMinOn (centeredRisk μ ν f n) Set.univ b ↔ b = 1 := by
  have h : 0 < VHM + EPV / n := by simpa [hv] using ha
  simp [isMinOn_centeredRisk_iff μ ν f n hn h, factor_eq_ratio hn, hv, ha.ne']

/-- With both variance components zero, every slope has zero risk and is a minimizer. -/
theorem centeredRisk_zero_variances (hn : 0 < n) (ha : VHM = 0) (hv : EPV = 0) (b : ℝ) :
    centeredRisk μ ν f n b = 0 ∧ IsMinOn (centeredRisk μ ν f n) Set.univ b := by
  have hz (c : ℝ) : centeredRisk μ ν f n c = 0 := by simp [centeredRisk_eq μ ν f n hn, ha, hv]
  exact ⟨hz b, isMinOn_univ_iff.mpr fun c ↦ le_of_eq ((hz b).trans (hz c).symm)⟩

end Domains.Economics.Actuarial.Buhlmann
