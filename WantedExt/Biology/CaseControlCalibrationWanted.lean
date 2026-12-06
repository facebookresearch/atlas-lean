/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.Contiguity
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Case–control shift and calibration of a Gaussian log-risk score -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WantedExt.Biology.CaseControlCalibrationWanted

/-- The measure with density `exp (T - μ - v / 2)` with respect to `P`. When `P` is a probability
measure and `T` has law `N(μ, v)` under `P`, this density is `exp T / E_P[exp T]`, so the measure
is the exponential tilt of `P` by `T`. -/
noncomputable def caseLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Ω → ℝ) (μ : ℝ) (v : ℝ≥0) : Measure Ω :=
  P.withDensity (fun ω => ENNReal.ofReal (Real.exp (T ω - μ - (v : ℝ) / 2)))

/-- AUC for independent draws from the case and population score laws, with half credit for ties.
The first coordinate is the case score; a larger score ranks as higher risk. -/
noncomputable def populationAUC {Ω : Type*} [MeasurableSpace Ω]
    (S : Ω → ℝ) (Q P : Measure Ω) : ℝ :=
  ((Q.map S).prod (P.map S)).real {z : ℝ × ℝ | z.2 < z.1} +
    (1 / 2 : ℝ) * ((Q.map S).prod (P.map S)).real {z : ℝ × ℝ | z.1 = z.2}

/-- Exact Gaussian case-law shift and calibration for true and estimated log-risk scores.
The true score has positive log-risk-scale variance `v`. The measurable scores `(E, T)` are
jointly Gaussian, and `E` has positive population variance. With `m = P[E]`, `s² = Var[E; P]`,
`c = cov[E, T; P]`, and `r = c / sqrt(s²)`, the case mean shifts by `v` for `T` and by `c` for
`E`. The estimated-score log density ratio has slope `c / s²`; multiplying `E` by that factor
produces variance and case mean shift `r²`. Here `r` is not the correlation coefficient.
The AUC formulas retain the orientation of `E` and count ties as one half, including the
constant calibrated score when `c = 0`. Measurability makes the event and score laws explicit.

The disease interpretation is approximate: a rare disease has risk approximately `exp T`,
and controls approximately follow the population law. This is not an exact Bernoulli model:
a nondegenerate Gaussian has positive probability of `T > 0`, where `exp T > 1`, however small
its mean. Risk and log-odds interpretations of the calibration factor inherit this approximation.
The discussion of adding signal or noise SNPs is qualitative and assumes no SNP-level model.
The centered Gaussian tilt prerequisite is
`MathlibExt.Probability.Statistics.Contiguity.gaussianReal_withDensity_exp`.

Source: N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk
prediction models for stratified disease prevention", Nature Reviews Genetics 17 (2016),
392–406, Box 2, https://doi.org/10.1038/nrg.2016.27. -/
public theorem_wanted caseControl_shift_calibration
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T E : Ω → ℝ) (μ : ℝ) (v : ℝ≥0)
    (hT : Measurable T) (hE : Measurable E)
    (hTlaw : HasLaw T (gaussianReal μ v) P) (hv : 0 < v)
    (hjoint : HasGaussianLaw (fun ω => (E ω, T ω)) P)
    (hEvar : 0 < Var[E; P]) :
    let Q := caseLaw P T μ v
    let m := P[E]
    let sSq := Var[E; P]
    let c := cov[E, T; P]
    let r := c / Real.sqrt sSq
    let a := c / sSq
    let K := fun ω => a * E ω
    let L := fun x : ℝ => Real.exp (a * (x - m) - c ^ 2 / (2 * sSq))
    Integrable (fun ω => Real.exp (T ω)) P ∧
    P[fun ω => Real.exp (T ω)] = Real.exp (μ + (v : ℝ) / 2) ∧
    IsProbabilityMeasure Q ∧
    (∀ A : Set Ω, MeasurableSet A →
      Q.real A = (∫ ω in A, Real.exp (T ω) ∂P) / P[fun ω => Real.exp (T ω)]) ∧
    (∀ ω, Real.exp (T ω - μ - (v : ℝ) / 2) =
      Real.exp (T ω) / P[fun ω => Real.exp (T ω)]) ∧
    HasLaw T (gaussianReal (μ + (v : ℝ)) v) Q ∧
    Var[T; P] = (v : ℝ) ∧
    populationAUC T Q P = cdf (gaussianReal 0 1) (Real.sqrt (v : ℝ) / Real.sqrt 2) ∧
    HasLaw E (gaussianReal m sSq.toNNReal) P ∧
    HasLaw E (gaussianReal (m + c) sSq.toNNReal) Q ∧
    Q.map E = (P.map E).withDensity (fun x => ENNReal.ofReal (L x)) ∧
    (∀ x, Real.log (L x) = a * (x - m) - c ^ 2 / (2 * sSq)) ∧
    HasLaw K (gaussianReal (a * m) (r ^ 2).toNNReal) P ∧
    HasLaw K (gaussianReal (a * m + r ^ 2) (r ^ 2).toNNReal) Q ∧
    Var[K; P] = r ^ 2 ∧ Var[K; Q] = r ^ 2 ∧ Q[K] - P[K] = r ^ 2 ∧
    populationAUC E Q P = cdf (gaussianReal 0 1) (r / Real.sqrt 2) ∧
    populationAUC K Q P = cdf (gaussianReal 0 1) (|r| / Real.sqrt 2) ∧
    (0 < c → populationAUC E Q P = populationAUC K Q P ∧
      (1 / 2 : ℝ) < populationAUC E Q P) ∧
    (c < 0 → populationAUC E Q P < (1 / 2 : ℝ) ∧
      populationAUC K Q P = 1 - populationAUC E Q P) ∧
    (c = 0 → (∀ ω, K ω = 0) ∧ Q.map E = P.map E ∧
      populationAUC E Q P = (1 / 2 : ℝ) ∧ populationAUC K Q P = (1 / 2 : ℝ))

end WantedExt.Biology.CaseControlCalibrationWanted
