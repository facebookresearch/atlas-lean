/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.AssociationTests.LiabilityThresholdCovariates
public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Liability threshold score test with fixed clinical covariates -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability (caseInd)
open MathlibExt.Probability.FiniteProbability (sampleMean sxy)
open Domains.Biology.StatisticalGenetics.LiabilityThresholdCovariates

namespace WantedExt.Biology.LiabilityThresholdScoreWanted

/-- Null posterior residual mean for case status `z = 1` or control status `z = 0`. -/
noncomputable def posteriorResidual (μ z : ℝ) : ℝ :=
  z * gaussianPDFReal 0 1 μ / cdf (gaussianReal 0 1) μ -
    (1 - z) * gaussianPDFReal 0 1 μ / (1 - cdf (gaussianReal 0 1) μ)

/-- For a measurable residual `e` with the standard normal law under a probability measure `P`,
covariate effects `c`, population means `tbar`, covariate values `t` and an affine term `m`, put
`μ = ∑ j, c j * (t j - tbar j) + m` and let `z = caseInd (μ + e) 0` be the case indicator. At every
outcome `ω`, `posteriorResidual μ (z ω)` is the mean of `e` under `P` conditioned on `{z = z ω}`. -/
theorem posteriorResidual_eq_conditional {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → ℝ) (hem : Measurable e)
    (he : HasLaw e (gaussianReal 0 1) P) {ι : Type*} [Fintype ι]
    (c tbar t : ι → ℝ) (m : ℝ) :
    let μ := ∑ j, c j * (t j - tbar j) + m
    let z := caseInd (fun ω => μ + e ω) 0
    ∀ ω, posteriorResidual μ (z ω) = ∫ x, e x ∂P[|{x | z x = z ω}] := by
  classical
  dsimp only
  obtain ⟨_, _, _, hcase, hcontrol, _, _⟩ :=
    posterior_mean_residual_liability hem he c tbar t m
  intro ω
  by_cases hz : caseInd (fun x => (∑ j, c j * (t j - tbar j) + m) + e x) 0 ω = 1
  · rw [hz]
    simpa [posteriorResidual] using hcase.symm
  · have hz0 : caseInd (fun x => (∑ j, c j * (t j - tbar j) + m) + e x) 0 ω = 0 := by
      simp only [caseInd, Set.indicator_apply] at hz ⊢
      split_ifs at hz ⊢ <;> simp_all
    rw [hz0]
    simpa [posteriorResidual, neg_div] using hcontrol.symm

/-- Prospective Bernoulli log-likelihood, holding covariate effects and the affine term fixed. -/
noncomputable def logLikelihood {α : Type*} [Fintype α]
    (μ g z : α → ℝ) (γ : ℝ) : ℝ :=
  ∑ i, (z i * Real.log (cdf (gaussianReal 0 1) (μ i + γ * g i)) +
    (1 - z i) * Real.log (1 - cdf (gaussianReal 0 1) (μ i + γ * g i)))

/-- Pearson sample correlation, using the existing centered sums of products. -/
noncomputable def sampleCorrelation {α : Type*} [Fintype α] (x y : α → ℝ) : ℝ :=
  sxy x y / Real.sqrt (sxy x x * sxy y y)

/-- The LT variance estimator `sxy g g * sxy r r / n`: the product of the centred sums of squares of
`g` and `r`, divided by the sample size `n = Fintype.card α`. -/
noncomputable def ltVarianceEstimator {α : Type*} [Fintype α] (g r : α → ℝ) : ℝ :=
  sxy g g * sxy r r / Fintype.card α

/-- With externally fixed covariate parameters, the liability threshold score at zero is the
sum of centered genotypes times null posterior residual means. Those means, and hence the
score, have expectation zero under the prospective null law conditional on the fixed design.
The LT normalization equals sample size times squared Pearson sample correlation whenever
both sample variances are positive, and converges in distribution to a chi-square law with
one degree of freedom.

Rows have `n + 2` independent individuals, allowing heterogeneous fixed genotypes and
covariates and requiring no independence between rows. The residual `γ * g + e` has standard
normal error `e`. Conditioning on covariates and genotypes is represented by fixing them and
stipulating the null Gaussian error law under that conditional sampling measure `P`.
The asymptotic claim explicitly requires positive total score variance, the Lindeberg
condition, and consistency of the specified LT variance estimator relative to that variance.
These are additional CLT and normalization hypotheses; centering alone does not imply them.
The Lindeberg and Slutsky conditions follow the formulations of A. W. van der Vaart,
Asymptotic Statistics (1998), Theorem 2.27 and Lemma 2.8.

Source: N. Zaitlen, S. Lindström, B. Pasaniuc et al., "Informed conditioning on clinical
covariates increases power in case-control association studies", PLoS Genetics 8 (2012),
e1003032, Methods "Association test using posterior mean value of underlying quantitative
trait" and Results "False-positive rate and correct null distribution",
https://doi.org/10.1371/journal.pgen.1003032. -/
public theorem_wanted liability_threshold_score_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    (c tbar : ι → ℝ) (m : ℝ)
    (t : (n : ℕ) → Fin (n + 2) → ι → ℝ)
    (g : (n : ℕ) → Fin (n + 2) → ℝ)
    (e : (n : ℕ) → Fin (n + 2) → Ω → ℝ)
    (hcenter : ∀ n, ∑ i, g n i = 0)
    (hem : ∀ n i, Measurable (e n i))
    (he : ∀ n i, HasLaw (e n i) (gaussianReal 0 1) P)
    (hindep : ∀ n, iIndepFun (e n) P) :
    letI : IsProbabilityMeasure (chiSquareMeasure 1) :=
      isProbabilityMeasure_chiSquareMeasure one_pos
    let μ := fun n i => ∑ j, c j * (t n i j - tbar j) + m
    let z := fun n i => caseInd (fun ω => μ n i + e n i ω) 0
    let r := fun n ω i => posteriorResidual (μ n i) (z n i ω)
    let U := fun n ω => ∑ i, g n i * r n ω i
    let V := fun n => ∑ i, variance (fun ω => g n i * r n ω i) P
    let Vhat := fun n ω => ltVarianceEstimator (g n) (r n ω)
    (∀ n i γ, P.real {ω | caseInd (fun x => μ n i + (γ * g n i + e n i x)) 0 ω = 1} =
      cdf (gaussianReal 0 1) (μ n i + γ * g n i)) ∧
    (∀ n ω, HasDerivAt (logLikelihood (μ n) (g n) (fun i => z n i ω)) (U n ω) 0) ∧
    (∀ n i ω, r n ω i = ∫ x, e n i x ∂P[|{x | z n i x = z n i ω}]) ∧
    (∀ n i, ∫ ω, r n ω i ∂P = 0) ∧
    (∀ n, ∫ ω, U n ω ∂P = 0) ∧
    (∀ n ω, 0 < sxy (g n) (g n) → 0 < sxy (r n ω) (r n ω) →
      U n ω ^ 2 / Vhat n ω = (n + 2 : ℕ) * sampleCorrelation (g n) (r n ω) ^ 2) ∧
    (∀ (_hV : ∀ n, 0 < V n)
      (_hLindeberg : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
        (∑ i, ∫ ω, if δ * Real.sqrt (V n) < |g n i * r n ω i|
          then (g n i * r n ω i) ^ 2 else 0 ∂P) / V n) atTop (𝓝 0))
      (_hconsistent : TendstoInMeasure P (fun n ω => Vhat n ω / V n) atTop (fun _ => 1)),
      TendstoInDistribution (fun n ω => U n ω ^ 2 / Vhat n ω) atTop
        (id : ℝ → ℝ) (fun _ => P) (chiSquareMeasure 1))

end WantedExt.Biology.LiabilityThresholdScoreWanted
