/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace WantedExt.Biology.PaintorWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Binary configurations containing at most `cap` causal SNPs. -/
noncomputable def configurations (m cap : ℕ) : Finset (Fin m → Bool) := by
  classical
  exact Finset.univ.filter fun C => (Finset.univ.filter fun i => C i = true).card ≤ cap

/-- Prior probability that SNP i is causal under the logistic annotation model: Real.sigmoid (γ
none + ∑ k, γ (some k) * (if a i k then 1 else 0)), that is 1 / (1 + exp (-(γ₀ + ∑ₖ γₖ aᵢₖ))), where
γ none is the intercept, γ (some k) the effect of annotation k, and a i k (read as 1 or 0) says
whether SNP i carries annotation k. -/
noncomputable def inclusionPrior {m K : ℕ} (a : Fin m → Fin K → Bool)
    (γ : Option (Fin K) → ℝ) (i : Fin m) : ℝ :=
  Real.sigmoid (γ none + ∑ k, γ (some k) * (if a i k then 1 else 0))

/-- Prior mass of the binary configuration C: the product over SNPs i of inclusionPrior a γ i if C i
is true and 1 - inclusionPrior a γ i otherwise (independent Bernoulli causal indicators),
defined on all configurations, before any cap and without renormalisation. -/
noncomputable def configurationPrior {m K : ℕ} (a : Fin m → Fin K → Bool)
    (γ : Option (Fin K) → ℝ) (C : Fin m → Bool) : ℝ :=
  ∏ i, if C i then inclusionPrior a γ i else 1 - inclusionPrior a γ i

/-- Conditional mean `Sigma (effects ∘ C)` of the association Z-scores. -/
noncomputable def conditionalMean {m : ℕ} (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (effects : Fin m → ℝ) (C : Fin m → Bool) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => ∑ l, Sigma i l * (effects l * (if C l then 1 else 0))

/-- Law of the Z-score vector of one locus given the configuration C: the multivariate Gaussian with
mean conditionalMean Sigma effects C = Sigma (effects ∘ C) and covariance matrix Sigma
(Mathlib's multivariateGaussian, the point mass at the mean when Sigma is not positive
semidefinite). -/
noncomputable def conditionalLaw {m : ℕ} (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (effects : Fin m → ℝ) (C : Fin m → Bool) : Measure (EuclideanSpace ℝ (Fin m)) :=
  multivariateGaussian (conditionalMean Sigma effects C) Sigma

/-- Capped evidence of one locus at the observed Z-scores Z: ∑ C ∈ configurations m cap, f C Z *
configurationPrior a γ C, the sum over the configurations with at most cap causal SNPs of f C Z
times the prior mass of C; it is the capped marginal likelihood when f C is the density of the
Z-scores given C. -/
noncomputable def evidence {m K : ℕ} (a : Fin m → Fin K → Bool)
    (f : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) (cap : ℕ) (γ : Option (Fin K) → ℝ) : ℝ :=
  ∑ C ∈ configurations m cap, f C Z * configurationPrior a γ C

/-- Posterior mass of the configuration C: f C Z * configurationPrior a γ C / evidence a f Z cap γ
if C has at most cap causal SNPs, and 0 otherwise (with x / 0 = 0). -/
noncomputable def configurationPosterior {m K : ℕ} (a : Fin m → Fin K → Bool)
    (f : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) (cap : ℕ) (γ : Option (Fin K) → ℝ)
    (C : Fin m → Bool) : ℝ := by
  classical
  exact if C ∈ configurations m cap then
    f C Z * configurationPrior a γ C / evidence a f Z cap γ else 0

/-- Posterior inclusion probability of SNP i: the sum of configurationPosterior a f Z cap γ C over
the configurations C with at most cap causal SNPs in which SNP i is causal (C i = true). -/
noncomputable def inclusionPosterior {m K : ℕ} (a : Fin m → Fin K → Bool)
    (f : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) (cap : ℕ) (γ : Option (Fin K) → ℝ) (i : Fin m) : ℝ := by
  classical
  exact ∑ C ∈ (configurations m cap).filter (fun C => C i = true),
    configurationPosterior a f Z cap γ C

/-- Product of capped locus likelihoods for loci modeled independently. -/
noncomputable def likelihood {J K : ℕ} {m : Fin J → ℕ}
    (a : ∀ j, Fin (m j) → Fin K → Bool)
    (f : ∀ j, (Fin (m j) → Bool) → EuclideanSpace ℝ (Fin (m j)) → ℝ)
    (Z : ∀ j, EuclideanSpace ℝ (Fin (m j))) (cap : ℕ) (γ : Option (Fin K) → ℝ) : ℝ :=
  ∏ j, evidence (a j) (f j) (Z j) cap γ

/-- EM M-step objective in γ, with the E-step posterior weights frozen at γold: ∑ j, ∑ C ∈
configurations (m j) cap, configurationPosterior (a j) (f j) (Z j) cap γold C * log
(configurationPrior (a j) γ C), the posterior-weighted log prior mass summed over loci and
capped configurations. -/
noncomputable def emObjective {J K : ℕ} {m : Fin J → ℕ}
    (a : ∀ j, Fin (m j) → Fin K → Bool)
    (f : ∀ j, (Fin (m j) → Bool) → EuclideanSpace ℝ (Fin (m j)) → ℝ)
    (Z : ∀ j, EuclideanSpace ℝ (Fin (m j))) (cap : ℕ)
    (γold γ : Option (Fin K) → ℝ) : ℝ :=
  ∑ j, ∑ C ∈ configurations (m j) cap,
    configurationPosterior (a j) (f j) (Z j) cap γold C *
      Real.log (configurationPrior (a j) γ C)

/-- An attained maximum-likelihood fit; existence or uniqueness is not assumed. -/
def MaximumLikelihoodFit {J K : ℕ} {m : Fin J → ℕ}
    (a : ∀ j, Fin (m j) → Fin K → Bool)
    (f : ∀ j, (Fin (m j) → Bool) → EuclideanSpace ℝ (Fin (m j)) → ℝ)
    (Z : ∀ j, EuclideanSpace ℝ (Fin (m j))) (cap : ℕ) (γ : Option (Fin K) → ℝ) : Prop :=
  IsMaxOn (likelihood a f Z cap) Set.univ γ

/-- An exact EM update maximizes the posterior-weighted log-prior. -/
def EMStep {J K : ℕ} {m : Fin J → ℕ}
    (a : ∀ j, Fin (m j) → Fin K → Bool)
    (f : ∀ j, (Fin (m j) → Bool) → EuclideanSpace ℝ (Fin (m j)) → ℝ)
    (Z : ∀ j, EuclideanSpace ℝ (Fin (m j))) (cap : ℕ)
    (γold γnew : Option (Fin K) → ℝ) : Prop :=
  IsMaxOn (emObjective a f Z cap γold) Set.univ γnew

/-- A fit without annotation `k` sets its effect to zero and refits all other coefficients. -/
def WithoutAnnotationFit {J K : ℕ} {m : Fin J → ℕ}
    (a : ∀ j, Fin (m j) → Fin K → Bool)
    (f : ∀ j, (Fin (m j) → Bool) → EuclideanSpace ℝ (Fin (m j)) → ℝ)
    (Z : ∀ j, EuclideanSpace ℝ (Fin (m j))) (cap : ℕ) (k : Fin K)
    (γ : Option (Fin K) → ℝ) : Prop :=
  γ (some k) = 0 ∧ IsMaxOn (likelihood a f Z cap) {β | β (some k) = 0} γ

/-- Twice the fitted log-likelihood difference for the full and reduced annotation models. -/
noncomputable def annotationLRT {J K : ℕ} {m : Fin J → ℕ}
    (a : ∀ j, Fin (m j) → Fin K → Bool)
    (f : ∀ j, (Fin (m j) → Bool) → EuclideanSpace ℝ (Fin (m j)) → ℝ)
    (Z : ∀ j, EuclideanSpace ℝ (Fin (m j))) (cap : ℕ)
    (γfull γnull : Option (Fin K) → ℝ) : ℝ :=
  2 * (Real.log (likelihood a f Z cap γfull) - Real.log (likelihood a f Z cap γnull))

/-- **PAINTOR annotation-informed fine-mapping across independent loci.** The binary annotation
prior is logistic and factors independently across SNPs; the conditional Z-score law is
`N(Sigma (effects ∘ C), Sigma)`. The capped locus sums, their product likelihood, normalized
configuration posteriors, and SNP inclusion posteriors are defined above. For every coefficient
vector γ and locus j: the inclusion prior equals 1 / (1 + exp (-(γ none + ∑ k, γ (some k) * (if
a j i k then 1 else 0)))) and the prior masses of all binary configurations sum to 1; the
likelihood and each locus evidence are positive, the configuration posteriors sum to 1 over the
capped configurations, and each inclusion posterior lies in [0, 1]. The EM objective is concave
in the new annotation coefficients with the old posterior weights fixed. An exact M-step
maximizes this objective; maximum-likelihood fits and annotation-deletion fits are represented
by `MaximumLikelihoodFit`, `EMStep`, and `WithoutAnnotationFit`. For a maximum-likelihood fit
γfull and a fit γnull without annotation k (the remaining coefficients refitted), annotationLRT
is nonnegative and equals 2 log (likelihood γfull / likelihood γnull).

The density formulation assumes positive-semidefinite LD matrices with unit diagonal and a
continuous, strictly positive Gaussian density `f`; this specifies the nonsingular observation
model and ensures positive evidence. Likelihoods and all posterior/EM sums use the same fixed
causal-count cap. The independent product prior is not renormalized over that cap: the locus
sums are the truncated marginal likelihood used in the finite configuration approximation.
Finite attained fits are hypotheses of the likelihood-ratio clause, not existence claims.

Source: G. Kichaev et al., "Integrating functional data to prioritize causal variants in
statistical fine-mapping studies", PLoS Genetics 10 (2014), e1004722,
https://doi.org/10.1371/journal.pgen.1004722, Methods, "PAINTOR probabilistic model" (Equations
1–5), "Model fitting", and "Measuring enrichment significance". Kichaev et al. sum over all
causal indicator vectors and "restrict the total number of potential causal variants at each
locus to three or less in practice" (Methods, PAINTOR probabilistic model). The source does not
prove the normalisation, positivity and range clauses or the nonnegativity of the
likelihood-ratio statistic. -/
public theorem_wanted paintor_model_properties (J K : ℕ) (m : Fin J → ℕ)
    (Sigma : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ) (effects : ∀ j, Fin (m j) → ℝ)
    (a : ∀ j, Fin (m j) → Fin K → Bool) (Z : ∀ j, EuclideanSpace ℝ (Fin (m j)))
    (f : ∀ j, (Fin (m j) → Bool) → EuclideanSpace ℝ (Fin (m j)) → ℝ)
    (cap : ℕ) (γold : Option (Fin K) → ℝ)
    (hLD : ∀ j, (Sigma j).PosSemidef) (hDiagonal : ∀ j i, Sigma j i i = 1)
    (hDensity : ∀ j C, conditionalLaw (Sigma j) (effects j) C =
      volume.withDensity (fun z => ENNReal.ofReal (f j C z)))
    (hContinuous : ∀ j C, Continuous (f j C)) (hPositive : ∀ j C z, 0 < f j C z) :
    (∀ (γ : Option (Fin K) → ℝ) j,
      (∀ i, inclusionPrior (a j) γ i =
        1 / (1 + Real.exp (-(γ none + ∑ k, γ (some k) * (if a j i k then 1 else 0))))) ∧
      (∑ C : Fin (m j) → Bool, configurationPrior (a j) γ C) = 1) ∧
    (∀ (γ : Option (Fin K) → ℝ), 0 < likelihood a f Z cap γ ∧
      ∀ j, 0 < evidence (a j) (f j) (Z j) cap γ ∧
        (∑ C ∈ configurations (m j) cap,
          configurationPosterior (a j) (f j) (Z j) cap γ C) = 1 ∧
        ∀ i, 0 ≤ inclusionPosterior (a j) (f j) (Z j) cap γ i ∧
          inclusionPosterior (a j) (f j) (Z j) cap γ i ≤ 1) ∧
    ConcaveOn ℝ Set.univ (emObjective a f Z cap γold) ∧
    (∀ (k : Fin K) (γfull γnull : Option (Fin K) → ℝ),
      MaximumLikelihoodFit a f Z cap γfull → WithoutAnnotationFit a f Z cap k γnull →
        0 ≤ annotationLRT a f Z cap γfull γnull ∧
          annotationLRT a f Z cap γfull γnull =
            2 * Real.log (likelihood a f Z cap γfull / likelihood a f Z cap γnull))

end WantedExt.Biology.PaintorWanted
