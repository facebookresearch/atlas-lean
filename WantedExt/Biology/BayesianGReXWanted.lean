/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Bayesian genetically regulated expression with cis- and trans-eQTL priors -/

@[expose] public section

namespace WantedExt.Biology.BayesianGReXWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Inclusion probabilities and relative slab variances; `true` denotes cis. -/
abbrev Hyperparameters := (Bool → unitInterval) × (Bool → ℝ≥0)

/-- Inverse-Gamma with shape `k` and scale `s`, obtained from Gamma with rate `s`. -/
noncomputable def inverseGamma (k s : ℝ) : Measure ℝ :=
  (gammaMeasure k s).map (fun x : ℝ => x⁻¹)

/-- The real-valued latent inclusion indicator. -/
def inclusion (γ : Bool) : ℝ := if γ then 1 else 0

/-- SNP effects in the latent representation `wᵢ = γᵢ βᵢ`. -/
def effects {p : ℕ} (γ : Fin p → Bool) (β : Fin p → ℝ) (i : Fin p) : ℝ :=
  inclusion (γ i) * β i

/-- The linear expression predictor. -/
def linearPredictor {n p : ℕ} (X : Fin n → Fin p → ℝ) (w : Fin p → ℝ)
    (j : Fin n) : ℝ := ∑ i, X j i * w i

/-- Independent inclusion indicators and Gaussian slabs, conditional on the hyperparameters. -/
noncomputable def latentPrior {p : ℕ} (isCis : Fin p → Bool) (σε2 : ℝ≥0)
    (θ : Hyperparameters) : Measure ((Fin p → Bool) × (Fin p → ℝ)) :=
  (Measure.pi fun i => bernoulliMeasure true false (θ.1 (isCis i))).prod
    (Measure.pi fun i => gaussianReal 0 (θ.2 (isCis i) * σε2))

/-- The class-specific spike-and-slab marginal. -/
noncomputable def spikeSlab (θ : Hyperparameters) (c : Bool) (σε2 : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal (θ.1 c : ℝ) • gaussianReal 0 (θ.2 c * σε2) +
    ENNReal.ofReal (1 - (θ.1 c : ℝ)) • Measure.dirac 0

/-- The BVSR sampling law, obtained by adding iid centered Gaussian residuals. -/
noncomputable def samplingLaw {n p : ℕ} (X : Fin n → Fin p → ℝ) (w : Fin p → ℝ)
    (σε2 : ℝ≥0) : Measure (Fin n → ℝ) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 σε2).map
    (fun ε j => linearPredictor X w j + ε j)

/-- Gaussian log-likelihood for the observed, covariate-adjusted expression. -/
noncomputable def logLikelihood {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (E : Fin n → ℝ) (σε2 : ℝ≥0) (γ : Fin p → Bool) (β : Fin p → ℝ) : ℝ :=
  ∑ j, Real.log (gaussianPDFReal (linearPredictor X (effects γ β) j) σε2 (E j))

/-- The joint posterior given reference expression and fixed reference genotypes. -/
noncomputable def posterior {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (P : Measure Ω) (X : Fin n → Fin p → ℝ) (E : Fin n → ℝ) (σε2 : ℝ≥0)
    (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ) : Measure Ω :=
  P.tilted (fun ω => logLikelihood X E σε2 (γ ω) (β ω))

/-- Exact posterior inclusion probability. -/
noncomputable def posteriorInclusionProbability {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (ν : Measure Ω) (γ : Ω → Fin p → Bool) (i : Fin p) : ℝ :=
  ∫ ω, inclusion (γ ω i) ∂ν

/-- Posterior mean of the slab effect conditional on inclusion; zero on a null event. -/
noncomputable def posteriorSlabMean {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (ν : Measure Ω) (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ) (i : Fin p) : ℝ :=
  ∫ ω, β ω i ∂ProbabilityTheory.cond ν {ω | γ ω i = true}

/-- Bayesian GReX computed from estimated inclusion probabilities and conditional slab means. -/
def grex {m p : ℕ} (Xtest : Fin m → Fin p → ℝ) (PPHat : Fin p → unitInterval)
    (wHat : Fin p → ℝ) (j : Fin m) : ℝ := ∑ i, Xtest j i * (PPHat i : ℝ) * wHat i

/-- In the BGW-TWAS Bayesian variable-selection expression model, SNPs on the target gene's
chromosome within one million base pairs are cis; all others are trans. Reference genotypes
and the observed, covariate-adjusted expression are centered. The sampling model is
`E = Xcis wcis + Xtrans wtrans + ε` with iid `N(0, σε2)` residuals. Conditional on the shared
hyperparameters, independent latent indicators and Gaussian slabs induce independent
spike-and-slab effects, with separate cis/trans inclusion probabilities and slab variances.
The inclusion hyperpriors are `Beta(a c, b c)` and the variance hyperpriors are
`IG(k c, s c)`, where `true` is cis and `false` is trans. The parameters of these proper
hyperpriors and the residual variance are positive.

For the likelihood-defined posterior given `E, X`, the posterior mean of each effect is its
posterior inclusion probability times its conditional slab mean. Consequently, GReX with
exact posterior weights is the posterior mean of the test-cohort linear predictor, averaging
over eQTL inclusion uncertainty. Estimated weights define GReX by the same finite sum; the
posterior-mean identification is asserted when those estimates equal the exact quantities.
The finite first moments required for the stated posterior means are explicit; no moment
condition is imposed on slabs when excluded, or on the prior. Centering is a condition on
observed inputs, not a restriction on every outcome of the Gaussian sampling law. TWAS uses
this imputed expression in an association test with the phenotype.

Source: J. M. Luningham, J. Chen, S. Tang, et al., "Bayesian Genome-wide TWAS Method to
Leverage both cis- and trans-eQTL Information through Summary Statistics", American Journal
of Human Genetics 107 (2020), 714–726, Material and Methods, Equations 1–5,
https://doi.org/10.1016/j.ajhg.2020.08.022. -/
public theorem_wanted grex_eq_posteriorMean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n p m : ℕ) (X : Fin n → Fin p → ℝ) (E : Fin n → ℝ)
    (Xtest : Fin m → Fin p → ℝ) (isCis : Fin p → Bool)
    (chromosome : Fin p → ℕ) (geneChromosome : ℕ) (distanceToGene : Fin p → ℕ)
    (hPartition : ∀ i, isCis i = true ↔
      chromosome i = geneChromosome ∧ distanceToGene i ≤ 1000000)
    (hCenteredX : ∀ i, ∑ j, X j i = 0) (hCenteredE : ∑ j, E j = 0)
    (σε2 : ℝ≥0) (hNoise : 0 < σε2)
    (a b k s : Bool → ℝ) (hHyper : ∀ c, 0 < a c ∧ 0 < b c ∧ 0 < k c ∧ 0 < s c)
    (H : Ω → Hyperparameters) (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ)
    (hH : Measurable H) (hγ : Measurable γ) (hβ : Measurable β)
    (hBeta : ∀ c, P.map (fun ω => (H ω).1 c : Ω → ℝ) = betaMeasure (a c) (b c))
    (hIG : ∀ c, P.map (fun ω => (H ω).2 c : Ω → ℝ) = inverseGamma (k c) (s c))
    (hLatent : ∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => (γ ω, β ω)) H P θ = latentPrior isCis σε2 θ)
    (hMean : ∀ i, Integrable (fun ω => β ω i)
      ((posterior P X E σε2 γ β).restrict {ω | γ ω i = true}))
    (PPHat : Fin p → unitInterval) (wHat : Fin p → ℝ) :
    (∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => effects (γ ω) (β ω)) H P θ =
        Measure.pi (fun i => spikeSlab θ (isCis i) σε2)) ∧
    (∀ w : Fin p → ℝ, samplingLaw X w σε2 =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
        (fun y => ∏ j, gaussianPDF (linearPredictor X w j) σε2 (y j))) ∧
    IsProbabilityMeasure (posterior P X E σε2 γ β) ∧
    (∀ i, 0 ≤ posteriorInclusionProbability (posterior P X E σε2 γ β) γ i ∧
      posteriorInclusionProbability (posterior P X E σε2 γ β) γ i ≤ 1 ∧
      (∫ ω, effects (γ ω) (β ω) i ∂posterior P X E σε2 γ β) =
        posteriorInclusionProbability (posterior P X E σε2 γ β) γ i *
          posteriorSlabMean (posterior P X E σε2 γ β) γ β i) ∧
    ((∀ i, (PPHat i : ℝ) = posteriorInclusionProbability (posterior P X E σε2 γ β) γ i ∧
      wHat i = posteriorSlabMean (posterior P X E σε2 γ β) γ β i) →
      ∀ j, grex Xtest PPHat wHat j =
        ∫ ω, linearPredictor Xtest (effects (γ ω) (β ω)) j ∂posterior P X E σε2 γ β)

end WantedExt.Biology.BayesianGReXWanted
