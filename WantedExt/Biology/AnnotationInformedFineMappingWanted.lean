/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Order.Filter.Extr

/-! # Annotation-informed hierarchical cis-eQTL fine-mapping -/

@[expose] public section

namespace WantedExt.Biology.AnnotationInformedFineMappingWanted

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.FineMapping
open scoped NNReal

/-- A finite mixture of bivariate normal priors for the additive and dominance effects (a, d) of one
SNP: component r has weight `weights r` (non-negative, summing to 1), mean `mean r` and positive
semidefinite covariance `covariance r`. Veyrieras et al. (2008, Methods, "Bayesian Regression
Model") draw (a, d) from mixtures of normal distributions centred on 0; the means here are
arbitrary. -/
structure EffectPrior (M : ℕ) where
  weights : PriorWeights (Fin M)
  mean : Fin M → EuclideanSpace ℝ (Fin 2)
  covariance : Fin M → Matrix (Fin 2) (Fin 2) ℝ
  covariance_posSemidef : ∀ r, (covariance r).PosSemidef

/-- The n × 2 design matrix of one SNP: row i is (`g i`, 𝟙[`g i` = 1]), the number 0, 1 or 2 of
copies of the minor allele carried by individual i and the heterozygote indicator (Veyrieras et al.
2008, Methods, "Bayesian Regression Model"). -/
def design {n : ℕ} (g : Fin n → Fin 3) : Matrix (Fin n) (Fin 2) ℝ :=
  fun i q => if q = 0 then (g i).val else if g i = 1 then 1 else 0

/-- The mean expression vector given the effects b = (a, d) of one SNP: entry i is μ + a g_i + d
𝟙[g_i = 1], where μ is the mean expression of genotype 0 (Veyrieras et al. 2008, Methods, "Bayesian
Regression Model"). -/
noncomputable def expressionMean {n : ℕ} (μ : ℝ) (g : Fin n → Fin 3)
    (b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 (fun i => μ + b 0 * (g i).val + b 1 * (if g i = 1 then 1 else 0))

/-- The likelihood of the expression vector y given the effects b = (a, d) of one SNP: the product
over individuals i of the normal density with mean `expressionMean μ g b i` and variance 1 / τ at
`y i`, the residuals being independent N(0, 1 / τ) (Veyrieras et al. 2008, Methods, "Bayesian
Regression Model"). At τ = 0 every factor is 0 (Lean's `0⁻¹ = 0` and Mathlib's zero-variance
density). -/
noncomputable def samplingLikelihood {n : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin n → Fin 3) (b : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, gaussianPDFReal (expressionMean μ g b i) τ⁻¹ (y i)

/-- The marginal likelihood of y when this SNP is the eQTN: ∑_r w_r ∫ `samplingLikelihood τ μ g b y`
dN(m_r, S_r)(b), the effects b = (a, d) integrated against the mixture prior A with weights w_r,
means m_r and covariances S_r, for fixed μ and τ (Veyrieras et al. 2008, Methods, "Bayesian
Regression Model"). -/
noncomputable def alternativeLikelihood {n M : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin n → Fin 3) (A : EffectPrior M) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ r, A.weights r * ∫ b, samplingLikelihood τ μ g b y
    ∂multivariateGaussian (A.mean r) (A.covariance r)

/-- The likelihood of y under the null hypothesis of no eQTN: the product over individuals i of the
normal density with mean μ and variance 1 / τ at `y i` (Veyrieras et al. 2008, Methods, "Bayesian
Regression Model"). -/
noncomputable def nullLikelihood {n : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, gaussianPDFReal μ τ⁻¹ (y i)

/-- The Bayes factor of one SNP, `alternativeLikelihood τ μ g A y / nullLikelihood τ μ y`: the
likelihood when this SNP is the eQTN over the likelihood under the null (Veyrieras et al. 2008,
Methods, Eq. (3)); it is 0 when the null likelihood is 0 (Lean's `x / 0 = 0`). -/
noncomputable def bayesFactor {n M : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin n → Fin 3) (A : EffectPrior M) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  alternativeLikelihood τ μ g A y / nullLikelihood τ μ y

/-- The annotation score ∑_l λ_l 𝟙[δ_{jl}] of SNP j: the sum of the annotation effects `Λ l` over
the annotations l that SNP j carries (Veyrieras et al. 2008, Methods, "The Hierarchical Model"). -/
noncomputable def annotationScore {J L : ℕ} (Λ : Fin L → ℝ)
    (δ : Fin J → Fin L → Bool) (j : Fin J) : ℝ :=
  ∑ l, Λ l * (if δ j l then 1 else 0)

/-- The prior probability exp(η_j) / ∑_{j'} exp(η_{j'}) that SNP j is the eQTN of the gene given
that exactly one of its SNPs is, with η_j = `annotationScore Λ δ j`: a logistic model in the
annotation indicators (Veyrieras et al. 2008, Methods, "The Hierarchical Model"). -/
noncomputable def annotationPrior {J L : ℕ} (Λ : Fin L → ℝ)
    (δ : Fin J → Fin L → Bool) (j : Fin J) : ℝ :=
  Real.exp (annotationScore Λ δ j) / ∑ j', Real.exp (annotationScore Λ δ j')

/-- The prior weight of an eQTN state of the gene: `p0` for the null state `none` (no eQTN) and
`(1 - p0) * annotationPrior Λ δ j` for the state `some j` in which SNP j is the single eQTN
(Veyrieras et al. 2008, Methods, "The Hierarchical Model"). No range is assumed on `p0`. -/
noncomputable def stateWeight {J L : ℕ} (p0 : ℝ) (Λ : Fin L → ℝ)
    (δ : Fin J → Fin L → Bool) : Option (Fin J) → ℝ
  | none => p0
  | some j => (1 - p0) * annotationPrior Λ δ j

/-- The likelihood of y in an eQTN state: `nullLikelihood τ μ y` for `none` and
`alternativeLikelihood τ μ (g j) (A j) y` for `some j`, with SNP j's genotypes `g j` and effect
prior `A j`. -/
noncomputable def stateLikelihood {n J M : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin J → Fin n → Fin 3) (A : Fin J → EffectPrior M)
    (y : EuclideanSpace ℝ (Fin n)) : Option (Fin J) → ℝ
  | none => nullLikelihood τ μ y
  | some j => alternativeLikelihood τ μ (g j) (A j) y

/-- The likelihood of the gene's expression vector, ∑_s
`stateWeight p0 Λ δ s * stateLikelihood τ μ g A y s` over the states `none` and `some j`, that is p0
P₀(y) + (1 - p0) ∑_j π_j P_j(y) (Veyrieras et al. 2008, Methods, "The Hierarchical Model"). -/
noncomputable def geneLikelihood {n J L M : ℕ} (τ : ℝ≥0) (μ p0 : ℝ)
    (Λ : Fin L → ℝ) (δ : Fin J → Fin L → Bool)
    (g : Fin J → Fin n → Fin 3) (A : Fin J → EffectPrior M)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ s, stateWeight p0 Λ δ s * stateLikelihood τ μ g A y s

/-- The posterior weight of the eQTN state s given y,
`stateWeight p0 Λ δ s * stateLikelihood τ μ g A y s / geneLikelihood τ μ p0 Λ δ g A y`, for the null
state as well; it is 0 when the denominator is 0 (Lean's `x / 0 = 0`). For `s = some j` it is the
posterior probability that SNP j is the eQTN (Veyrieras et al. 2008, Methods, "Posterior
Probabilities", Eq. (12)). -/
noncomputable def statePosterior {n J L M : ℕ} (τ : ℝ≥0) (μ p0 : ℝ)
    (Λ : Fin L → ℝ) (δ : Fin J → Fin L → Bool)
    (g : Fin J → Fin n → Fin 3) (A : Fin J → EffectPrior M)
    (y : EuclideanSpace ℝ (Fin n)) (s : Option (Fin J)) : ℝ :=
  stateWeight p0 Λ δ s * stateLikelihood τ μ g A y s /
    geneLikelihood τ μ p0 Λ δ g A y

/-- Annotation-informed hierarchical fine-mapping with zero or one cis-eQTN per gene.
Normal-mixture integration of the additive and dominance regression gives analytical Bayes
factors, the gene likelihood ratio and the unconditional SNP posterior. Independent genes
share `Λ`; their log likelihood differs from the displayed fitting objective by the sum of
null log likelihoods. Maximizers coincide, without asserting existence of a maximizer.
For two SNPs of one gene with equal Bayes factors, the one with the larger annotation score has
at least the other's posterior weight, and strictly more when `p0 < 1`; at `p0 = 1` all SNP
posterior weights vanish.

The finite sample, gene, candidate, annotation and mixture index sets and positive residual
precision are the background conditions of the regression model. Every gene `k` has at least one
candidate SNP, `0 < J k` (`hJ`), and `0 ≤ p0 θ` and `p0 θ ≤ 1` for every `θ` (`hp0`). `Θ` ranges
over admissible parameters, including effect-prior parameters. Null-model parameters `μ` and `τ` are
fixed with respect to `Θ`, as required when omitting their log likelihood terms. Posterior
normalization reuses `pip` on `Option (Fin (J k))`, retaining the null state.

Source: J.-B. Veyrieras et al., "High-resolution mapping of expression-QTLs yields insight into
human gene regulation", PLoS Genetics 4 (2008), e1000214, Methods, "Hierarchical Model", Equations
(2)–(10), and "Posterior Probabilities", Equation (12),
https://doi.org/10.1371/journal.pgen.1000214. -/
public theorem_wanted annotationInformedHierarchicalModel
    (Θ : Type*) (K L : ℕ) (n J M : Fin K → ℕ) (hJ : ∀ k, 0 < J k)
    (τ : Fin K → ℝ≥0) (hτ : ∀ k, τ k ≠ 0) (μ : Fin K → ℝ)
    (g : (k : Fin K) → Fin (J k) → Fin (n k) → Fin 3)
    (δ : (k : Fin K) → Fin (J k) → Fin L → Bool)
    (Y : (k : Fin K) → EuclideanSpace ℝ (Fin (n k)))
    (p0 : Θ → ℝ) (hp0 : ∀ θ, 0 ≤ p0 θ ∧ p0 θ ≤ 1)
    (Λ : Θ → Fin L → ℝ)
    (A : Θ → (k : Fin K) → Fin (J k) → EffectPrior (M k)) :
    let BF := fun θ k j => bayesFactor (τ k) (μ k) (g k j) (A θ k j) (Y k)
    let π := fun θ k j => annotationPrior (Λ θ) (δ k) j
    let P := fun θ k => geneLikelihood (τ k) (μ k) (p0 θ) (Λ θ) (δ k) (g k) (A θ k) (Y k)
    let post := fun θ k s =>
      statePosterior (τ k) (μ k) (p0 θ) (Λ θ) (δ k) (g k) (A θ k) (Y k) s
    let R := fun θ k => p0 θ + (1 - p0 θ) * ∑ j, π θ k j * BF θ k j
    let objective := fun θ => ∑ k, Real.log (R θ k)
    let logLikelihood := fun θ => Real.log (∏ k, P θ k)
    (∀ θ k j, alternativeLikelihood (τ k) (μ k) (g k j) (A θ k j) (Y k) =
      ∑ r, (A θ k j).weights r * multivariateGaussianPDFReal
        (toLp 2 (fun _ => μ k) + toEuclideanLin (design (g k j)) ((A θ k j).mean r))
        (design (g k j) * (A θ k j).covariance r * (design (g k j))ᵀ +
          ((τ k)⁻¹ : ℝ≥0) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ)) (Y k)) ∧
    (∀ θ k j, 0 < BF θ k j) ∧
    (∀ θ k, (∑ j, π θ k j) = 1 ∧ ∀ j, 0 < π θ k j) ∧
    (∀ θ k, P θ k / nullLikelihood (τ k) (μ k) (Y k) = R θ k) ∧
    (∀ θ, logLikelihood θ = (∑ k, Real.log (nullLikelihood (τ k) (μ k) (Y k))) +
      objective θ) ∧
    (∀ θ, IsMaxOn logLikelihood Set.univ θ ↔ IsMaxOn objective Set.univ θ) ∧
    (∀ θ k, ∃ w : PriorWeights (Option (Fin (J k))),
      (∀ s, w s = stateWeight (p0 θ) (Λ θ) (δ k) s) ∧
      (∀ s, post θ k s = pip w (fun s => s.elim 1 (BF θ k)) s) ∧
      (∀ j, post θ k (some j) = (1 - p0 θ) * π θ k j * BF θ k j / R θ k) ∧
      post θ k none = p0 θ / R θ k) ∧
    (∀ θ k (j j' : Fin (J k)), BF θ k j = BF θ k j' →
      (annotationScore (Λ θ) (δ k) j ≤ annotationScore (Λ θ) (δ k) j' →
        post θ k (some j) ≤ post θ k (some j')) ∧
      (p0 θ < 1 → annotationScore (Λ θ) (δ k) j < annotationScore (Λ θ) (δ k) j' →
        post θ k (some j) < post θ k (some j'))) ∧
    (∀ θ k, p0 θ = 1 → ∀ j, post θ k (some j) = 0)

end WantedExt.Biology.AnnotationInformedFineMappingWanted
