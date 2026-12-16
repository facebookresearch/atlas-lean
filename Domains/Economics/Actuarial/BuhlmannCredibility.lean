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

The class and claim spaces are finite and have measurable singletons. Draw one class `θ` from
the probability prior `μ`. Given `θ`, draw `n` claims from the product of `n` copies of the
component probability law `ν θ`. The joint law is `μ ⊗ₘ sampleKernel n ν`; the class is not
redrawn for each observation.

The target `M` is the class mean, `B` is the sample mean, and `m₀` is the portfolio mean. The
squared error of `m₀ + b (B − m₀)` is integrable even for `n = 0`. The common-mean identity,
risk formula and optimality results require `0 < n`: for an empty sample `B` is zero by Lean's
division convention, not an observed average.

Hans Bühlmann, [*Experience Rating and Credibility*](https://doi.org/10.1017/S0515036100008989),
ASTIN Bulletin 4 (1967), 199–207. Section 4 (p. 204) specifies sampling within a fixed risk;
§5 (pp. 205–207) derives the centered predictor, its quadratic risk and the coefficient
`n / (n + k)` with `k = v / a` for `a > 0`. Here `a` is the variance of the class mean, not the
paper's intercept, and `v` is the expected within-class variance. We specialize the calculation
to finite laws. The limit and zero-variance cases are deductions. The limit concerns the
coefficient alone; the affine predictor need not be the posterior mean.
-/

@[expose] public section

namespace Domains.Economics.Actuarial.Buhlmann

open Filter MeasureTheory ProbabilityTheory MathlibExt.Probability
open FiniteMixture
open scoped Topology

/-- The ratio `n a / (n a + v)` for real `a, v` and natural `n`, using real division
(in particular, division by zero gives zero). For its interpretation as the optimal slope
with `0 < n` in a finite mixture, see `isMinOn_centeredRisk_iff`. -/
noncomputable def credibilityFactor (a v : ℝ) (n : ℕ) : ℝ := n * a / (n * a + v)

/-- For fixed between-class variance `a > 0` and expected within-class variance `v ≥ 0`,
the Bühlmann credibility factor tends to one as the sample size grows. -/
theorem tendsto_credibilityFactor {a v : ℝ} (ha : 0 < a) (_hv : 0 ≤ v) :
    Tendsto (credibilityFactor a v) atTop (𝓝 1) := by
  unfold credibilityFactor
  simpa only [zero_add, div_self ha.ne', mul_comm a, add_comm v] using
    tendsto_add_mul_div_add_mul_atTop_nhds 0 v a ha.ne'

/-- With `a = 0`, the ratio is zero for every real `v` and every sample size, including
`n = 0`. This algebraic identity alone says nothing about optimality. -/
@[simp] theorem credibilityFactor_zero_between (v : ℝ) (n : ℕ) :
    credibilityFactor 0 v n = 0 := by simp [credibilityFactor]

variable {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]

/-- The real Bochner integral of the claim `f` against the component measure `ν θ`.
The definition requires neither normalization nor integrability. In the finite probability
model, each `ν θ` is a probability law on a finite claim space with measurable singletons,
so `f` is integrable and this integral is the mean claim in class `θ`. -/
noncomputable def classMean (ν : Θ → Measure S) (f : S → ℝ) (θ : Θ) : ℝ := ∫ s, f s ∂ν θ

/-- The sum of the observed claims divided by `n`: their arithmetic mean when `0 < n`,
and zero by the convention for real division when `n = 0`. -/
noncomputable def sampleMean (f : S → ℝ) {n : ℕ} (x : Fin n → S) : ℝ := (∑ i, f (x i)) / n

variable [Finite Θ] [Finite S] [MeasurableSingletonClass Θ] [MeasurableSingletonClass S]
variable (μ : Measure Θ) [IsProbabilityMeasure μ] (ν : Θ → Measure S)
variable [∀ θ, IsProbabilityMeasure (ν θ)] (f : S → ℝ) (n : ℕ)

local notation "P" => μ ⊗ₘ sampleKernel n ν
local notation "m₀" => ∫ θ, classMean ν f θ ∂μ
local notation "M" => (fun z : Θ × (Fin n → S) ↦ classMean ν f (Prod.fst z))
local notation "B" => (fun z : Θ × (Fin n → S) ↦ sampleMean f (Prod.snd z))

/-- The real Bochner integral of `(m₀ + b (B − m₀) − M)²` against `μ ⊗ₘ sampleKernel n ν`.
The definition requires a finite class space with measurable singletons, but not a finite
claim space, probability measures, or an integrability hypothesis. In the finite probability
model the squared error is integrable: this is the expected loss for predicting the latent
class mean `M` from the sample mean `B`, centered at the portfolio mean `m₀`. -/
noncomputable def centeredRisk (b : ℝ) : ℝ := ∫ z, (m₀ + b * (B z - m₀) - M z) ^ 2 ∂P

/-- For `0 < n`, the latent class mean and the sample mean both have expectation equal
to the portfolio mean. The class and claim spaces are finite with measurable singletons.
The joint law draws one class `θ` from the probability prior `μ` and then draws the sample
from the product of `n` copies of the component probability law `ν θ`. -/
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

/-- The squared prediction error is integrable for every real slope and every sample
size, including `n = 0`. The class and claim spaces are finite with measurable singletons;
one class is drawn from the probability prior, and its component probability law supplies
the conditional product distribution of all `n` claims. Zero-mass classes are allowed. -/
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

/-- For `0 < n` the expected squared error at slope `b` is `a (1 − b)² + (v/n) b²`,
where `a` is the variance of the class mean and `v` is the expected within-class variance.
The class and claim spaces are finite with measurable singletons. Given one class drawn from
the probability prior, the sample has the product of `n` copies of its component probability law. -/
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

/-- For `0 < n` and positive sample-mean variance `a + v/n`, using slope `b` instead of
the credibility factor `Z` increases risk by `(a + v/n) (b − Z)²`. The class and claim spaces
are finite with measurable singletons. One class is drawn from the probability prior; given
that class, the `n` observations have the product law of its component probability measure. -/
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

/-- For `0 < n` and positive sample-mean variance `a + v/n`, a real slope minimizes
the centered risk over all real slopes if and only if it equals the credibility factor.
The class and claim spaces are finite with measurable singletons; the probability prior selects
one class, whose component probability law gives the conditional product law for `n` claims. -/
theorem isMinOn_centeredRisk_iff (hn : 0 < n) (h : 0 < VHM + EPV / n) (b : ℝ) :
    IsMinOn (centeredRisk μ ν f n) Set.univ b ↔ b = credibilityFactor VHM EPV n := by
  obtain ⟨hcov, hvar⟩ : covariance M B P = VHM ∧ variance B P = VHM + EPV / n :=
    buhlmann_moments μ ν f n hn
  have hr := funext (risk_eq_variance μ ν f n hn)
  rw [hr, ControlVariate.isMinOn_variance_adjusted_iff .of_discrete .of_discrete (hvar.symm ▸ h),
    hcov, hvar, factor_eq_ratio hn]

/-- For `0 < n`, zero between-class variance and positive expected within-class variance
give zero as the unique optimal slope. The class and claim spaces are finite with measurable
singletons. The probability prior selects one class, and the claims are conditionally i.i.d.
with that class's component probability law. -/
theorem isMinOn_centeredRisk_zero_between (hn : 0 < n) (ha : VHM = 0) (hv : 0 < EPV) (b : ℝ) :
    IsMinOn (centeredRisk μ ν f n) Set.univ b ↔ b = 0 := by
  have h : 0 < VHM + EPV / n := by rw [ha, zero_add]; exact div_pos hv (Nat.cast_pos.mpr hn)
  rw [isMinOn_centeredRisk_iff μ ν f n hn h, ha, credibilityFactor_zero_between]

/-- For `0 < n`, positive between-class variance and zero expected within-class variance
give one as the unique optimal slope. The class and claim spaces are finite with measurable
singletons. The probability prior selects one class, and the claims are conditionally i.i.d.
with that class's component probability law. -/
theorem isMinOn_centeredRisk_zero_within (hn : 0 < n) (ha : 0 < VHM) (hv : EPV = 0) (b : ℝ) :
    IsMinOn (centeredRisk μ ν f n) Set.univ b ↔ b = 1 := by
  have h : 0 < VHM + EPV / n := by simpa [hv] using ha
  simp [isMinOn_centeredRisk_iff μ ν f n hn h, factor_eq_ratio hn, hv, ha.ne']

/-- For `0 < n`, if the variance of the class mean and the expected within-class variance
are both zero, every real slope has zero risk and is a minimizer. The class and claim spaces
are finite with measurable singletons. One class is drawn from the probability prior, and
its component probability law supplies the conditional product distribution of the `n` claims. -/
theorem centeredRisk_zero_variances (hn : 0 < n) (ha : VHM = 0) (hv : EPV = 0) (b : ℝ) :
    centeredRisk μ ν f n b = 0 ∧ IsMinOn (centeredRisk μ ν f n) Set.univ b := by
  have hz (c : ℝ) : centeredRisk μ ν f n c = 0 := by simp [centeredRisk_eq μ ν f n hn, ha, hv]
  exact ⟨hz b, isMinOn_univ_iff.mpr fun c ↦ le_of_eq ((hz b).trans (hz c).symm)⟩

end Domains.Economics.Actuarial.Buhlmann
