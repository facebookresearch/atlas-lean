/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.WithDensity

import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# PAINTOR annotation-informed fine-mapping

This module defines the following declarations in the namespace `WantedExt.Biology.PaintorWanted`:
`WantedExt.Biology.PaintorWanted.configurations`,
`WantedExt.Biology.PaintorWanted.inclusionPrior`,
`WantedExt.Biology.PaintorWanted.configurationPrior`,
`WantedExt.Biology.PaintorWanted.conditionalMean`,
`WantedExt.Biology.PaintorWanted.conditionalLaw`,
`WantedExt.Biology.PaintorWanted.evidence`,
`WantedExt.Biology.PaintorWanted.configurationPosterior`,
`WantedExt.Biology.PaintorWanted.inclusionPosterior`,
`WantedExt.Biology.PaintorWanted.likelihood`,
`WantedExt.Biology.PaintorWanted.emObjective`,
`WantedExt.Biology.PaintorWanted.MaximumLikelihoodFit`,
`WantedExt.Biology.PaintorWanted.WithoutAnnotationFit`, and
`WantedExt.Biology.PaintorWanted.annotationLRT`. They specify independent logistic priors,
Gaussian conditional laws, capped marginal likelihoods, posterior probabilities, and fitted models.

## Main results

The private lemmas `WantedExt.Biology.PaintorWanted.prior_pos`,
`WantedExt.Biology.PaintorWanted.prior_sum`, `WantedExt.Biology.PaintorWanted.evidence_pos`,
`WantedExt.Biology.PaintorWanted.posterior_nonneg`,
`WantedExt.Biology.PaintorWanted.posterior_sum`, and
`WantedExt.Biology.PaintorWanted.inclusion_bounds` establish the finite probability identities.
`WantedExt.Biology.PaintorWanted.log_prior_concave` uses the convexity of softplus, and
`WantedExt.Biology.PaintorWanted.objective_concave` combines the nonnegative frozen weights.

`WantedExt.Biology.PaintorWanted.paintor_model_properties` proves prior normalization, positive
evidence and likelihood, posterior normalization and inclusion bounds, EM concavity, and the
fitted likelihood-ratio properties under the stated Gaussian density and fit hypotheses.

Source: G. Kichaev et al., "Integrating functional data to prioritize causal variants in
statistical fine-mapping studies", PLoS Genetics 10 (2014), e1004722,
https://doi.org/10.1371/journal.pgen.1004722, Methods, "PAINTOR probabilistic model" (Equations
1–5), "Model fitting", and "Measuring enrichment significance". Kichaev et al. sum over all
causal indicator vectors and "restrict the total number of potential causal variants at each
locus to three or less in practice" (Methods, PAINTOR probabilistic model). The source does not
prove the normalisation, positivity and range clauses or the nonnegativity of the
likelihood-ratio statistic.
-/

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

private theorem prior_pos {m K : ℕ} (a : Fin m → Fin K → Bool)
    (γ : Option (Fin K) → ℝ) (C : Fin m → Bool) :
    0 < configurationPrior a γ C := by
  apply Finset.prod_pos
  intro i _
  split
  · exact Real.sigmoid_pos _
  · exact sub_pos.mpr (Real.sigmoid_lt_one _)

private theorem prior_sum {m K : ℕ} (a : Fin m → Fin K → Bool)
    (γ : Option (Fin K) → ℝ) :
    (∑ C : Fin m → Bool, configurationPrior a γ C) = 1 := by
  classical
  unfold configurationPrior
  calc
    (∑ C : Fin m → Bool, ∏ i, if C i then inclusionPrior a γ i else
        1 - inclusionPrior a γ i) =
        ∏ i, ∑ b : Bool, if b then inclusionPrior a γ i else 1 - inclusionPrior a γ i :=
      (Fintype.prod_sum (fun (i : Fin m) (b : Bool) =>
        if b then inclusionPrior a γ i else 1 - inclusionPrior a γ i)).symm
    _ = 1 := by simp

private theorem evidence_pos {m K : ℕ} (a : Fin m → Fin K → Bool)
    (f : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) (cap : ℕ) (γ : Option (Fin K) → ℝ)
    (hf : ∀ C z, 0 < f C z) : 0 < evidence a f Z cap γ := by
  classical
  apply Finset.sum_pos
  · intro C _
    exact mul_pos (hf C Z) (prior_pos a γ C)
  · exact ⟨fun _ => false, by simp [configurations]⟩

private theorem posterior_nonneg {m K : ℕ} (a : Fin m → Fin K → Bool)
    (f : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) (cap : ℕ) (γ : Option (Fin K) → ℝ)
    (hf : ∀ C z, 0 < f C z) (C : Fin m → Bool) :
    0 ≤ configurationPosterior a f Z cap γ C := by
  classical
  unfold configurationPosterior
  split
  · exact (div_pos (mul_pos (hf C Z) (prior_pos a γ C))
      (evidence_pos a f Z cap γ hf)).le
  · exact le_rfl

private theorem posterior_sum {m K : ℕ} (a : Fin m → Fin K → Bool)
    (f : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) (cap : ℕ) (γ : Option (Fin K) → ℝ)
    (hf : ∀ C z, 0 < f C z) :
    (∑ C ∈ configurations m cap, configurationPosterior a f Z cap γ C) = 1 := by
  classical
  calc
    (∑ C ∈ configurations m cap, configurationPosterior a f Z cap γ C) =
        (∑ C ∈ configurations m cap, f C Z * configurationPrior a γ C) /
          evidence a f Z cap γ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro C hC
      simp [configurationPosterior, hC]
    _ = 1 := div_self (evidence_pos a f Z cap γ hf).ne'

private theorem inclusion_bounds {m K : ℕ} (a : Fin m → Fin K → Bool)
    (f : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Z : EuclideanSpace ℝ (Fin m)) (cap : ℕ) (γ : Option (Fin K) → ℝ)
    (hf : ∀ C z, 0 < f C z) (i : Fin m) :
    0 ≤ inclusionPosterior a f Z cap γ i ∧ inclusionPosterior a f Z cap γ i ≤ 1 := by
  classical
  constructor
  · exact Finset.sum_nonneg fun C _ => posterior_nonneg a f Z cap γ hf C
  · calc
      inclusionPosterior a f Z cap γ i ≤
          ∑ C ∈ configurations m cap, configurationPosterior a f Z cap γ C :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun C _ _ => posterior_nonneg a f Z cap γ hf C)
      _ = 1 := posterior_sum a f Z cap γ hf

private theorem log_prior_concave {m K : ℕ} (a : Fin m → Fin K → Bool)
    (C : Fin m → Bool) :
    ConcaveOn ℝ Set.univ (fun γ : Option (Fin K) → ℝ =>
      Real.log (configurationPrior a γ C)) := by
  classical
  have hlog (t : ℝ) : Real.log (Real.sigmoid t) = -Real.softplus (-t) := by
    simpa using congrArg Neg.neg (Real.neg_log_sigmoid t)
  have hterm (i : Fin m) : ConcaveOn ℝ Set.univ
      (fun γ : Option (Fin K) → ℝ =>
        Real.log (if C i then inclusionPrior a γ i else 1 - inclusionPrior a γ i)) := by
    let L : (Option (Fin K) → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj none + ∑ k : Fin K,
        (if a i k then (1 : ℝ) else 0) • LinearMap.proj (some k)
    have hL (γ : Option (Fin K) → ℝ) :
        L γ = γ none + ∑ k, γ (some k) * (if a i k then 1 else 0) := by
      simp only [L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]
      simp [mul_comm]
    have hs (A : (Option (Fin K) → ℝ) →ₗ[ℝ] ℝ) :
        ConcaveOn ℝ Set.univ (fun γ => -Real.softplus (A γ)) := by
      simpa only [Set.preimage_univ, Function.comp_def, Pi.neg_def] using
        (Real.convexOn_softplus.comp_linearMap A).neg
    cases hC : C i
    · simpa only [hC, Bool.false_eq_true, ite_false, inclusionPrior, ← Real.sigmoid_neg,
        hlog, neg_neg, Set.preimage_univ, Pi.neg_apply, Function.comp_def, hL]
        using hs L
    · simpa only [hC, ite_true, inclusionPrior, hlog, Set.preimage_univ, Pi.neg_apply,
        Function.comp_def, LinearMap.neg_apply, hL]
        using hs (-L)
  have hprod (γ : Option (Fin K) → ℝ) :
      Real.log (configurationPrior a γ C) =
        ∑ i, Real.log (if C i then inclusionPrior a γ i else 1 - inclusionPrior a γ i) := by
    apply Real.log_prod
    intro i _
    split
    · exact (Real.sigmoid_pos _).ne'
    · exact (sub_pos.mpr (Real.sigmoid_lt_one _)).ne'
  refine ⟨convex_univ, fun x hx y hy u v hu hv huv => ?_⟩
  dsimp only
  rw [hprod, hprod, hprod]
  simpa only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib] using
    Finset.sum_le_sum (fun i _ => (hterm i).2 hx hy hu hv huv)

private theorem objective_concave {J K : ℕ} {m : Fin J → ℕ}
    (a : ∀ j, Fin (m j) → Fin K → Bool)
    (f : ∀ j, (Fin (m j) → Bool) → EuclideanSpace ℝ (Fin (m j)) → ℝ)
    (Z : ∀ j, EuclideanSpace ℝ (Fin (m j))) (cap : ℕ)
    (γold : Option (Fin K) → ℝ) (hf : ∀ j C z, 0 < f j C z) :
    ConcaveOn ℝ Set.univ (emObjective a f Z cap γold) := by
  classical
  refine ⟨convex_univ, fun x hx y hy u v hu hv huv => ?_⟩
  simp only [emObjective, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro C _
  simpa only [mul_add, mul_left_comm, mul_assoc, smul_eq_mul] using
    mul_le_mul_of_nonneg_left ((log_prior_concave (a j) C).2 hx hy hu hv huv)
      (posterior_nonneg (a j) (f j) (Z j) cap γold (hf j) C)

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
public theorem paintor_model_properties (J K : ℕ) (m : Fin J → ℕ)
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
    := by
  classical
  have _ := hLD
  have _ := hDiagonal
  have _ := hDensity
  have _ := hContinuous
  have hEvidence (γ : Option (Fin K) → ℝ) (j : Fin J) :
      0 < evidence (a j) (f j) (Z j) cap γ :=
    evidence_pos (a j) (f j) (Z j) cap γ (hPositive j)
  have hLikelihood (γ : Option (Fin K) → ℝ) : 0 < likelihood a f Z cap γ :=
    Finset.prod_pos fun j _ => hEvidence γ j
  refine ⟨?_, ?_, objective_concave a f Z cap γold hPositive, ?_⟩
  · intro γ j
    exact ⟨fun i => by simp [inclusionPrior, Real.sigmoid_def], prior_sum (a j) γ⟩
  · intro γ
    refine ⟨hLikelihood γ, fun j => ?_⟩
    exact ⟨hEvidence γ j, posterior_sum (a j) (f j) (Z j) cap γ (hPositive j),
      inclusion_bounds (a j) (f j) (Z j) cap γ (hPositive j)⟩
  · intro k γfull γnull hfull _
    have hle : likelihood a f Z cap γnull ≤ likelihood a f Z cap γfull :=
      hfull (Set.mem_univ γnull)
    constructor
    · exact mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.log_le_log (hLikelihood γnull) hle))
    · rw [annotationLRT, Real.log_div (hLikelihood γfull).ne' (hLikelihood γnull).ne']

end WantedExt.Biology.PaintorWanted
