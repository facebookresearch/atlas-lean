/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FullSibIBDVariance
public import Domains.Biology.StatisticalGenetics.GREML
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

namespace WantedExt.Biology.SibPairHasemanElstonWanted

open MeasureTheory ProbabilityTheory Filter Real
open Domains.Biology.StatisticalGenetics.FullSibIBD
open MathlibExt.Biology.StatisticalGenetics.GREML (heEstimate)

/-- The sample mean, with divisor equal to the number of observations. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- Sharing centered across the sampled full-sib pairs. -/
noncomputable def centered {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - sampleMean x

/-- The empirical sharing variance, with divisor `n`, rather than `n - 1`. -/
noncomputable def sharingVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, centered x i ^ 2) / n

/-- A star matrix encoding scalar regression in `heEstimate`: only edges from vertex zero
carry centered predictors. Its synthetic vertices are not additional biological individuals. -/
noncomputable def regressionMatrix {n : ℕ} (x : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.cases (Fin.cases 0 (centered x) j) (fun _ => 0) i

/-- Regression with an intercept, encoded using the existing through-origin HE estimator.
The leading synthetic response is one, so its cross-products are the scalar responses. -/
noncomputable def slopeEstimate {n : ℕ} (x d : Fin n → ℝ) : ℝ :=
  heEstimate (regressionMatrix x) (Fin.cases 1 d)

/-- Squared phenotype differences within full-sib pairs. -/
def squaredDifferences {n : ℕ} (y : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  ((y i).1 - (y i).2) ^ 2

/-- The narrow-sense heritability estimate `-slopeEstimate x (squaredDifferences y) / (2 pHat)`:
minus the regression slope of the squared phenotype differences on the sharing, divided by twice
the supplied phenotypic variance estimate `pHat`. -/
noncomputable def heritabilityEstimate {n : ℕ} (x : Fin n → ℝ)
    (y : Fin n → ℝ × ℝ) (pHat : ℝ) : ℝ :=
  -slopeEstimate x (squaredDifferences y) / (2 * pHat)

/-- The residual variance used in the normal-phenotype working approximation: the variance
of a squared centered normal difference with variance `2 p (1 - t)`. -/
noncomputable def normalDifferenceSquareVariance (p t : ℝ) : ℝ :=
  Var[fun z : ℝ => z ^ 2; gaussianReal 0 (2 * p * (1 - t)).toNNReal]

/-- The homoscedastic working slope variance, computed from the normal squared-difference
variance and the predictor sum of squares `n v`. -/
noncomputable def workingSlopeVariance (n : ℕ) (p t v : ℝ) : ℝ :=
  normalDifferenceSquareVariance p t / (n * v)

/-- The slope contribution to the delta-method variance of heritability, freezing the
phenotypic variance denominator at its population value. -/
noncomputable def workingHeritabilityVariance (n : ℕ) (p t v : ℝ) : ℝ :=
  workingSlopeVariance n p t v / (4 * p ^ 2)

/-- The noncentrality parameter of the normal Wald reference: squared effect divided by
its working sampling variance. -/
noncomputable def waldNoncentrality (effect samplingVariance : ℝ) : ℝ :=
  effect ^ 2 / samplingVariance

/-- First-order linearization of `-betaHat / (2 pHat)` at `(-2 a, p)`. -/
noncomputable def linearizedHeritability {n : ℕ} (x : Fin n → ℝ)
    (y : Fin n → ℝ × ℝ) (pHat p a : ℝ) : ℝ :=
  -slopeEstimate x (squaredDifferences y) / (2 * p) - a / p ^ 2 * (pHat - p)

/-- **Sib-pair Haseman–Elston heritability from realized genome-wide IBD.**

Condition on the observed sharing of `n` full-sib pairs with non-inbred parents. In the
additive model, the two phenotypes of each pair have equal means, variance `p = sigma_P^2`,
and covariance `p t + a (pi - 1/2)`, where `a = sigma_A^2`; dominance is absent. Independent
pairs and joint normality are the sampling assumptions. The hypotheses `hp` and `hDesign`
assume positive phenotypic variance and a nonconstant sharing design. The intercept absorbs the
common covariance `p t - a/2`, which is not required to vanish.

The centered regression has expected slope `-2 a` and gives `h2Hat = -betaHat / (2 pHat)`.
The normal squared-difference calculation gives the page's working variances and Wald
noncentrality. These are approximations, not exact finite-sample variances: the exact
conditional slope variance and a relative error bound are included. If
`delta = a / (2 p (1 - t))`, replacing conditional difference variances by their mean incurs
relative error at most `2 delta + delta^2`. The linearized variance displays the additional
denominator-variance and sampling-covariance terms; the reported approximation drops these
terms as well. No equality for the variance of the nonlinear plug-in ratio is asserted.

The predictor variance in a conditional finite sample is empirical. The i.i.d. convergence
clause connects it to the variance of the existing Haldane genome-sharing model. Single-locus
specialization uses that model's locus variance `1/8`. QTL equivalence compares the same `n`
and `t`. The human illustration uses the long-chromosome approximation with 22 autosomes and
35 Morgans, retaining the prerequisite's exact exponential remainder separately. Here a
parameter representing `h^2` or `q^2` is squared to express `h^4` or `q^4`.

An arbitrary shared additive family shift cancels from differences and the slope. This is the
within-family environmental interpretation; it does not remove the additive covariance and
sampling assumptions above, and phenotypic variance must still refer to the trait studied.

Source: P. M. Visscher, S. E. Medland, M. A. R. Ferreira et al.,
*Assumption-free estimation of heritability from genome-wide identity-by-descent sharing
between full siblings*, PLoS Genetics 2 (2006), e41, doi:10.1371/journal.pgen.0020041,
Materials and Methods, “Sampling variance of estimators of genetic variance” and
“Variance of genome-wide IBD sharing”. -/
public theorem_wanted sib_pair_haseman_elston
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) (ν : Measure Γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ι : Type*} [Fintype ι] [Nonempty ι] (l : ι → ℝ)
    (M : FullSibHaldaneModel μ l) (hl : ∀ k, 0 < l k)
    (n : ℕ) (hn : 0 < n) (realizations : Fin n → Ω)
    (Y : Fin n → Γ → ℝ × ℝ) (p a t : ℝ)
    (hp : 0 < p) (ha : 0 ≤ a) (haP : a ≤ p) (ht : t < 1)
    (hMem : ∀ i, MemLp (fun ω => (Y i ω).1) 2 ν ∧
      MemLp (fun ω => (Y i ω).2) 2 ν)
    (hMeans : ∀ i, ν[fun ω => (Y i ω).1] = ν[fun ω => (Y i ω).2])
    (hVariance : ∀ i, Var[fun ω => (Y i ω).1; ν] = p ∧
      Var[fun ω => (Y i ω).2; ν] = p)
    (hAdditive : ∀ i, cov[fun ω => (Y i ω).1, fun ω => (Y i ω).2; ν] =
      p * t + a * (M.genomeIBD (realizations i) - 1 / 2))
    (hDesign : 0 < sharingVariance (fun i => M.genomeIBD (realizations i))) :
    let x : Fin n → ℝ := fun i => M.genomeIBD (realizations i)
    let d : Γ → Fin n → ℝ := fun ω => squaredDifferences (fun i => Y i ω)
    let b : Γ → ℝ := fun ω => slopeEstimate x (d ω)
    let h : Γ → ℝ := fun ω => heritabilityEstimate x (fun i => Y i ω) p
    let v := sharingVariance x
    let delta := a / (2 * p * (1 - t))
    let B := workingSlopeVariance n p t v
    let H := workingHeritabilityVariance n p t v
    (∀ ω, b ω = (∑ i, centered x i * d ω i) / (∑ i, centered x i ^ 2) ∧
      ∀ alpha beta : ℝ,
        (∑ i, (d ω i - (sampleMean (d ω) - b ω * sampleMean x) - b ω * x i) ^ 2) ≤
          ∑ i, (d ω i - alpha - beta * x i) ^ 2) ∧
    (∀ i, ν[fun ω => d ω i] = 2 * p * (1 - t) + a - 2 * a * x i) ∧
    ν[b] = -2 * a ∧
    (∀ ω pHat, heritabilityEstimate x (fun i => Y i ω) pHat = -b ω / (2 * pHat)) ∧
    ν[h] = a / p ∧
    B = 8 * p ^ 2 * (1 - t) ^ 2 / (n * v) ∧
    H = 2 * (1 - t) ^ 2 / (n * v) ∧
    waldNoncentrality (a / p) H = n * (a / p) ^ 2 * v / (2 * (1 - t) ^ 2) ∧
    ((∀ i, HasGaussianLaw (Y i) ν) → iIndepFun Y ν →
      Var[b; ν] =
        8 * (∑ i, centered x i ^ 2 * (p * (1 - t) - a * (x i - 1 / 2)) ^ 2) /
          (∑ i, centered x i ^ 2) ^ 2 ∧
      |Var[b; ν] - B| ≤ (2 * delta + delta ^ 2) * B ∧
      |Var[h; ν] - H| ≤ (2 * delta + delta ^ 2) * H ∧
      (∀ (pHat : Γ → ℝ), MemLp pHat 2 ν →
        Var[fun ω => linearizedHeritability x (fun i => Y i ω) (pHat ω) p a; ν] =
          Var[b; ν] / (4 * p ^ 2) + a ^ 2 * Var[pHat; ν] / p ^ 4 +
            a * cov[b, pHat; ν] / p ^ 3) ∧
      (2 * delta + delta ^ 2 < 1 →
        |waldNoncentrality (a / p) (Var[h; ν]) - waldNoncentrality (a / p) H| ≤
          waldNoncentrality (a / p) H * (2 * delta + delta ^ 2) /
            (1 - (2 * delta + delta ^ 2)))) ∧
    (∀ k, ∀ z ∈ Set.Icc 0 (l k), Var[M.ibdProportion k z; μ] = 1 / 8) ∧
    (workingSlopeVariance n p t (1 / 8) = 64 * p ^ 2 * (1 - t) ^ 2 / n ∧
      workingHeritabilityVariance n p t (1 / 8) = 16 * (1 - t) ^ 2 / n ∧
      ∀ q2 : ℝ, waldNoncentrality q2 (workingHeritabilityVariance n p t (1 / 8)) =
        n * q2 ^ 2 / (16 * (1 - t) ^ 2)) ∧
    (∀ vPop : ℝ, 0 < vPop → ∀ q2 : ℝ, 0 ≤ q2 →
      (waldNoncentrality (a / p) (workingHeritabilityVariance n p t vPop) =
        waldNoncentrality q2 (workingHeritabilityVariance n p t (1 / 8)) ↔
          (a / p) ^ 2 * vPop = q2 ^ 2 / 8) ∧
      ((a / p) ^ 2 * vPop = q2 ^ 2 / 8 ↔ q2 = sqrt (8 * vPop) * (a / p))) ∧
    |sqrt (8 * (1 / (16 * 35) - 22 / (64 * 35 ^ 2)) : ℝ) - 0.11| < 0.005 ∧
    Var[M.genomeIBD; μ] =
      1 / (16 * ∑ k, l k) - (Fintype.card ι : ℝ) / (64 * (∑ k, l k) ^ 2) +
        (∑ k, exp (-(4 * l k))) / (64 * (∑ k, l k) ^ 2) ∧
    (∀ (X : ℕ → Γ → ℝ), iIndepFun X ν →
      (∀ i, HasLaw (X i) (μ.map M.genomeIBD) ν) →
      TendstoInMeasure ν
        (fun m ω => sharingVariance (fun i : Fin m => X i.val ω)) atTop
        (fun _ => Var[M.genomeIBD; μ])) ∧
    (∀ (C : Fin n → Γ → ℝ) ω,
      slopeEstimate x (squaredDifferences (fun i =>
        ((Y i ω).1 + C i ω, (Y i ω).2 + C i ω))) = b ω ∧
      ∀ pHat, heritabilityEstimate x (fun i =>
        ((Y i ω).1 + C i ω, (Y i ω).2 + C i ω)) pHat =
          heritabilityEstimate x (fun i => Y i ω) pHat)

end WantedExt.Biology.SibPairHasemanElstonWanted
