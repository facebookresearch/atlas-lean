/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import CSLibExt.MachineLearning.Bayesian.Density
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# DDx-PRS posteriors for liability configurations

Analytical Gaussian likelihoods and clinical priors determine diagnostic probabilities.
-/

@[expose] public section

namespace WantedExt.Biology.DDxPRSPosteriorWanted

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction
open MathlibExt.Probability.FiniteProbability
open scoped ENNReal BigOperators

/-- Above-threshold statuses of the disorders, with equality assigned to the case side. -/
noncomputable def configuration {n : ℕ} (t : Fin n → ℝ)
    (l : EuclideanSpace ℝ (Fin n)) : Fin n → Bool :=
  fun k => decide (t k ≤ l k)

/-- The liability region corresponding to a configuration. -/
def liabilityRegion {n : ℕ} (t : Fin n → ℝ) (c : Fin n → Bool) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {l | configuration t l = c}

/-- Assemble liabilities and liability-scale scores in a single Gaussian vector. -/
def jointVector {n : ℕ} (l s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun k => l k) (fun k => s k))

/-- The liability coordinates of a joint vector. -/
def liabilities {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => x (Sum.inl k))

/-- The score coordinates of a joint vector. -/
def scores {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => x (Sum.inr k))

/-- A configuration's truncation region in the joint liability-score space. -/
def jointRegion {n : ℕ} (t : Fin n → ℝ) (c : Fin n → Bool) :
    Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  liabilities ⁻¹' liabilityRegion t c

/-- The union of configurations assigned to a diagnostic category. -/
def diagnosticRegion {n : ℕ} {D : Type*} (t : Fin n → ℝ)
    (classify : (Fin n → Bool) → D) (d : D) :
    Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  {x | classify (configuration t (liabilities x)) = d}

/-- Allocate a clinical category prior according to random population sampling within that
category. Positive category masses are required for the probability interpretation. -/
noncomputable def configurationPrior {n : ℕ} {D : Type*} (t : Fin n → ℝ)
    (classify : (Fin n → Bool) → D) (clinical : D → ℝ≥0∞)
    (G : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (c : Fin n → Bool) : ℝ≥0∞ :=
  clinical (classify c) * G (jointRegion t c) / G (diagnosticRegion t classify (classify c))

/-- Density of a nonsingular Gaussian in dimension `2 * n`. The positive definite covariance
assumption in `ddx_prs_posterior` excludes the totalized zero-denominator cases. -/
noncomputable def jointDensity {n : ℕ} (m : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(dotProduct (fun a => x a - m a)
    (V⁻¹ *ᵥ (fun a => x a - m a))) / 2) /
      ((2 * Real.pi) ^ n * Real.sqrt V.det))

/-- Integrate the analytical joint density over a configuration and normalize by its
population mass. This is the score likelihood under the truncated Gaussian model. -/
noncomputable def configurationLikelihood {n : ℕ} (t : Fin n → ℝ)
    (m : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (c : Fin n → Bool) (s : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (∫⁻ l in liabilityRegion t c, jointDensity m V (jointVector l s)) /
    (multivariateGaussian m V) (jointRegion t c)

/-- Marginal score density for the clinical mixture of configurations. -/
noncomputable def evidence {n : ℕ} (p : (Fin n → Bool) → ℝ≥0∞)
    (q : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (s : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∑ c, q c s * p c

/-- Bayes weights, interpreted as probabilities only at positive finite evidence. -/
noncomputable def configurationPosterior {n : ℕ} (p : (Fin n → Bool) → ℝ≥0∞)
    (q : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (s : EuclideanSpace ℝ (Fin n)) (c : Fin n → Bool) : ℝ≥0∞ :=
  q c s * p c / evidence p q s

/-- Sum configuration probabilities over the fixed diagnostic classification table. -/
noncomputable def diagnosticPosterior {n : ℕ} {D : Type*} [DecidableEq D]
    (classify : (Fin n → Bool) → D) (post : (Fin n → Bool) → ℝ≥0∞) (d : D) : ℝ≥0∞ :=
  ∑ c, if classify c = d then post c else 0

/-- Transform each case-control score using its prevalence, training case fraction, and the
supplied analytical liability-scale transformation. -/
def liabilityScores {n : ℕ} (transform : Fin n → ℝ → ℝ → ℝ → ℝ)
    (K P raw : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => transform k (K k) (P k) (raw k))

/-- Full empirical score covariance in the reference panel, using divisor `r`. It includes
training-induced covariance; it is not adjusted by subtracting shared-control inflation. -/
noncomputable def referenceCovariance {n r : ℕ}
    (ref : Fin r → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => sxy (fun i => ref i k) (fun i => ref i l) / r

/-- **DDx-PRS configuration and diagnostic posteriors.** The `2^n` liability-threshold regions
partition the population. Random sampling within each diagnostic category allocates its clinical
prior to these regions. A joint Gaussian model supplies their truncated score likelihoods;
Bayes weights give the configuration posterior and their diagnostic sums are probabilities.

The case-control score transformation and the analytical liability and liability-score covariance
prescriptions are supplied model inputs. Their arguments are prevalences, case fractions,
liability-scale SNP heritabilities, genetic correlations, and reference-panel score covariances.
The population identity `corrSq_liability_eq` does not derive the case-control transformation.
The cross-trait models identify genetic cross-moments, with potentially overlapping training
samples; they are not assumed to establish standardized association scores. The full empirical
reference covariance includes shared-control inflation.

Positive definite joint covariance, positive truncation/category masses, and positive finite
evidence ensure all normalizations are valid. The posterior kernel is identified almost
everywhere under the evidence law, as in
`Cslib.MachineLearning.Bayesian.posterior_ae_eq_of_mul_eq`; the displayed Bayes weights are
pointwise on the stated evidence domain. Normalization is a conclusion, not a hypothesis.
All densities below are explicit Gaussian integrals of these inputs. No labeled tuning sample
is an argument of the construction.

Source: W. J. Peyrot, G. Panagiotaropoulou, L. M. Olde Loohuis et al., "Distinguishing different
psychiatric disorders using DDx-PRS", Nature Genetics (2026),
https://doi.org/10.1038/s41588-026-02684-x, Results, "Overview of methods", Equation (1),
and Methods, "DDx-PRS method", steps 1–4 and Equation (2). -/
theorem_wanted ddx_prs_posterior {n r M pool : ℕ} (hn : 0 < n) (hr : 0 < r)
    {D Ω : Type*} [Fintype D] [DecidableEq D] [MeasurableSpace Ω]
    (training : Measure Ω) (cross : Fin n → Fin n → CrossTraitModel training pool M)
    (t P : Fin n → ℝ) (hP : ∀ k, 0 < P k ∧ P k < 1)
    (N : Fin n → ℕ) (ld χ : Fin n → Fin M → ℝ)
    (rG : Matrix (Fin n) (Fin n) ℝ)
    (transform : Fin n → ℝ → ℝ → ℝ → ℝ)
    (refRaw : Fin r → Fin n → ℝ) (raw : Fin n → ℝ)
    (liabilityCov : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ)
    (liabilityScoreCov : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (m : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hV : V.PosDef)
    (classify : (Fin n → Bool) → D) (clinical : D → ℝ≥0∞)
    (hclinical : ∑ d, clinical d = 1)
    (κ : Kernel (Fin n → Bool) (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel κ]
    (hκ : ∀ c, κ c = (cond (multivariateGaussian m V) (jointRegion t c)).map scores)
    (hstandard : ∀ k, m (Sum.inl k) = 0 ∧ V (Sum.inl k) (Sum.inl k) = 1)
    (hcross : ∀ k l, (cross k l).rhoG = rG k l *
      Real.sqrt (liabilityH2Hat (t k) (P k) (N k) M (ld k) (χ k)) *
      Real.sqrt (liabilityH2Hat (t l) (P l) (N l) M (ld l) (χ l)))
    (hblocks :
      let h2 := fun k => liabilityH2Hat (t k) (P k) (N k) M (ld k) (χ k);
      let R := referenceCovariance
        (fun i => liabilityScores transform (fun k => prevalence (t k)) P (refRaw i));
      (∀ k l, V (Sum.inl k) (Sum.inl l) = liabilityCov h2 rG k l) ∧
      (∀ k l, V (Sum.inr k) (Sum.inr l) = R k l) ∧
      (∀ k, m (Sum.inr k) = sampleMean (fun i =>
        liabilityScores transform (fun l => prevalence (t l)) P (refRaw i) k)) ∧
      (∀ k l, V (Sum.inl k) (Sum.inr l) = liabilityScoreCov h2 rG R k l))
    (hregions : ∀ c, 0 < (multivariateGaussian m V) (jointRegion t c))
    (hcategories : ∀ d, 0 < (multivariateGaussian m V) (diagnosticRegion t classify d)) :
    let G := multivariateGaussian m V;
    let p := configurationPrior t classify clinical G;
    let q := configurationLikelihood t m V;
    let prior := ∑ c, (p c).toNNReal • Measure.dirac c;
    (Fintype.card (Fin n → Bool) = 2 ^ n) ∧
    (∀ l, ∃! c, l ∈ liabilityRegion t c) ∧
    (∀ l k, caseInd (fun y : EuclideanSpace ℝ (Fin n) => y k) (t k) l =
      if configuration t l k then 1 else 0) ∧
    (∀ k, G.real {x | t k ≤ x (Sum.inl k)} = prevalence (t k)) ∧
    (∀ d, ∑ c, (if classify c = d then p c else 0) = clinical d) ∧
    (∑ c, p c = 1) ∧
    (prior = Measure.count.withDensity p) ∧
    (G = volume.withDensity (jointDensity m V)) ∧
    (∀ c, κ c = volume.withDensity (q c)) ∧
    (κ ∘ₘ prior = volume.withDensity (evidence p q)) ∧
    (∀ᵐ s ∂(κ ∘ₘ prior), 0 < evidence p q s ∧ evidence p q s < ⊤ ∧
      ∀ c, (κ†prior) s {c} = configurationPosterior p q s c) ∧
    (∀ s, 0 < evidence p q s → evidence p q s < ⊤ →
      (∀ c, configurationPosterior p q s c ≤ 1) ∧
      (∑ c, configurationPosterior p q s c = 1) ∧
      (∀ d, diagnosticPosterior classify (configurationPosterior p q s) d ≤ 1) ∧
      (∑ d, diagnosticPosterior classify (configurationPosterior p q s) d = 1)) ∧
    (∀ᵐ s ∂(κ ∘ₘ prior), ∀ d, (κ†prior) s {c | classify c = d} =
      diagnosticPosterior classify (configurationPosterior p q s) d) ∧
    (let s := liabilityScores transform (fun k => prevalence (t k)) P raw;
      0 < evidence p q s → evidence p q s < ⊤ →
        ∑ d, diagnosticPosterior classify (configurationPosterior p q s) d = 1)

end WantedExt.Biology.DDxPRSPosteriorWanted
