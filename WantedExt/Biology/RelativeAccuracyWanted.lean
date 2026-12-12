/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.RelativeAccuracyWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- **Standardized genotype.** For a minor-allele frequency $p$ and a minor-allele count $x$, the
value $(x - 2p)/\sqrt{2p(1-p)}$. When $2p(1-p) \le 0$, that is, when $p \notin (0, 1)$, the
square root is taken to be $0$ and so is the quotient. -/
def standardizedGenotype (p x : ℝ) : ℝ :=
  (x - 2 * p) / Real.sqrt (2 * p * (1 - p))

/-- **Covariance matrix of a pair of causal effects.** For a number $M_C$ of causal variants,
reals $h_0, h_1$ and a real $\rho$, the $2 \times 2$ matrix whose entry $(l, m)$ is $h_l^2/M_C$
when $l = m$ and $\rho\,h_l h_m/M_C$ when $l \ne m$. The indices $0, 1$ stand for the source's
populations $1, 2$. When $M_C = 0$, every entry is $0$. -/
def effectCovariance (MC : ℕ) (h : Fin 2 → ℝ) (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun l m => (if l = m then h l ^ 2 else ρ * h l * h m) / MC

/-- **Tagging ratio.** For $M_C$ causal variants and $M_T$ score SNPs, minor-allele frequencies
$p_{k,l}$ of the score SNPs and LD correlations $r_{jk,l}$ between causal variant $j$ and score
SNP $k$ in population $l$, the quotient

$$\frac{\sum_{k} \sqrt{p_{k,1}(1-p_{k,1}) / \bigl(p_{k,0}(1-p_{k,0})\bigr)}\;
\sum_{j} r_{jk,0}\, r_{jk,1}}{\sum_{k} \sum_{j} r_{jk,0}^2},$$

with $j$ ranging over the $M_C$ causal variants and $k$ over the $M_T$ score SNPs. The indices
$0, 1$ stand for the source's populations $1, 2$. A quotient by $0$ is taken to be $0$, inside
the square root as well as for the whole ratio, and the square root of a negative number is
taken to be $0$. -/
def taggingRatio (MC MT : ℕ) (p : Fin MT → Fin 2 → ℝ)
    (r : Fin MC → Fin MT → Fin 2 → ℝ) : ℝ :=
  (∑ k, Real.sqrt (p k 1 * (1 - p k 1) / (p k 0 * (1 - p k 0))) *
    (∑ j, r j k 0 * r j k 1)) / (∑ k, ∑ j, r j k 0 ^ 2)

/-- **The two-population additive model.** For $M_C > 0$ causal variants and $M_T > 0$ score
SNPs, populations indexed by $l \in \{0, 1\}$ (the source's populations $1, 2$), the data are:

* a probability measure $\mu$ on a space $\Omega$ of effect draws and, for $j < M_C$, effects
  $\beta_j = (\beta_{j,0}, \beta_{j,1}) \colon \Omega \to \mathbb{R}^2$ that are independent
  across $j$, square integrable in each coordinate, and each with the centered bivariate normal
  law whose covariance matrix (`effectCovariance`) has entries $h_l^2/M_C$ on the diagonal and
  $\rho\,h_0 h_1/M_C$ off it, a matrix assumed positive semidefinite;
* reals $h_0, h_1$ with $0 \le h_l$, $h_l^2 \le 1$ and $h_0 > 0$, and a real $\rho$ with
  $-1 \le \rho \le 1$;
* for each population $l$, a probability measure $\nu_l$ on a space $\Xi$ of individuals;
* minor-allele frequencies $p_{k,l}$ of the score SNPs and $p^{(c)}_{j,l}$ of the causal
  variants, each in $(0, 1/2]$;
* minor-allele counts $x_{j,l} \colon \Xi \to \mathbb{R}$ of the causal variants and
  $d_{k,l} \colon \Xi \to \mathbb{R}$ of the score SNPs that, under $\nu_l$, lie in
  $\{0, 1, 2\}$ almost surely, are square integrable, and have means $2p^{(c)}_{j,l}$ and
  $2p_{k,l}$ and variances $2p^{(c)}_{j,l}(1-p^{(c)}_{j,l})$ and $2p_{k,l}(1-p_{k,l})$;
* residuals $e_l \colon \Xi \to \mathbb{R}$, square integrable under $\nu_l$, with covariance
  $0$ with every $x_{j,l}$ and every $d_{k,l}$ and with variance $1 - h_l^2$;
* LD correlations $r_{jk,l}$, each equal to the covariance under $\nu_l$ of the standardized
  genotypes (`standardizedGenotype`) of causal variant $j$ and score SNP $k$;

such that, in each population, the standardized genotypes of two distinct score SNPs have
covariance $0$ under $\nu_l$, and $\sum_k \sum_j r_{jk,0}^2 > 0$. -/
structure Model (Ω Ξ : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ] (MC MT : ℕ) where
  causalCount_pos : 0 < MC
  scoreCount_pos : 0 < MT
  μ : Measure Ω
  effects_probability : IsProbabilityMeasure μ
  ν : Fin 2 → Measure Ξ
  population_probability : ∀ l, IsProbabilityMeasure (ν l)
  beta : Fin MC → Ω → EuclideanSpace ℝ (Fin 2)
  h : Fin 2 → ℝ
  heritability_range : ∀ l, 0 ≤ h l ∧ h l ^ 2 ≤ 1
  baseline_heritability_pos : 0 < h 0
  ρ : ℝ
  effectCorrelation_range : -1 ≤ ρ ∧ ρ ≤ 1
  effectCovariance_valid : (effectCovariance MC h ρ).PosSemidef
  effects_normal : ∀ j, HasLaw (beta j) (multivariateGaussian 0 (effectCovariance MC h ρ)) μ
  effects_independent : iIndepFun beta μ
  effects_squareIntegrable : ∀ j l, MemLp (fun ω => beta j ω l) 2 μ
  p : Fin MT → Fin 2 → ℝ
  pc : Fin MC → Fin 2 → ℝ
  scoreMAF_range : ∀ k l, 0 < p k l ∧ p k l ≤ 1 / 2
  causalMAF_range : ∀ j l, 0 < pc j l ∧ pc j l ≤ 1 / 2
  x : Fin MC → Fin 2 → Ξ → ℝ
  dosage : Fin MT → Fin 2 → Ξ → ℝ
  causalCount_range : ∀ j l, ∀ᵐ ξ ∂ν l, x j l ξ ∈ ({0, 1, 2} : Set ℝ)
  scoreCount_range : ∀ k l, ∀ᵐ ξ ∂ν l, dosage k l ξ ∈ ({0, 1, 2} : Set ℝ)
  causal_squareIntegrable : ∀ j l, MemLp (x j l) 2 (ν l)
  score_squareIntegrable : ∀ k l, MemLp (dosage k l) 2 (ν l)
  causal_mean : ∀ j l, ∫ ξ, x j l ξ ∂ν l = 2 * pc j l
  score_mean : ∀ k l, ∫ ξ, dosage k l ξ ∂ν l = 2 * p k l
  causal_variance : ∀ j l, variance (x j l) (ν l) = 2 * pc j l * (1 - pc j l)
  score_variance : ∀ k l, variance (dosage k l) (ν l) = 2 * p k l * (1 - p k l)
  residual : Fin 2 → Ξ → ℝ
  residual_squareIntegrable : ∀ l, MemLp (residual l) 2 (ν l)
  residual_causal_orthogonal : ∀ j l, covariance (x j l) (residual l) (ν l) = 0
  residual_score_orthogonal : ∀ k l, covariance (dosage k l) (residual l) (ν l) = 0
  residual_variance : ∀ l, variance (residual l) (ν l) = 1 - h l ^ 2
  r : Fin MC → Fin MT → Fin 2 → ℝ
  ld : ∀ j k l, r j k l = covariance
    (fun ξ => standardizedGenotype (pc j l) (x j l ξ))
    (fun ξ => standardizedGenotype (p k l) (dosage k l ξ)) (ν l)
  score_uncorrelated : ∀ l k k', k ≠ k' →
    covariance (fun ξ => standardizedGenotype (p k l) (dosage k l ξ))
      (fun ξ => standardizedGenotype (p k' l) (dosage k' l ξ)) (ν l) = 0
  taggingDenominator_pos : 0 < ∑ k, ∑ j, r j k 0 ^ 2

/-- **Score weights.** For an effect draw $\omega$ and a score SNP $k$, the weight
$w_k(\omega) = \bigl(\sum_j r_{jk,0}\,\beta_{j,0}(\omega)\bigr) / \sqrt{2p_{k,0}(1-p_{k,0})}$,
with $j$ ranging over the causal variants, computed in population $0$ (the source's
population $1$). -/
def Model.weight {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (ω : Ω) (k : Fin MT) : ℝ :=
  (∑ j, D.r j k 0 * D.beta j ω 0) / Real.sqrt (2 * D.p k 0 * (1 - D.p k 0))

/-- **Genetic value.** For a population $l$, an effect draw $\omega$ and an individual $\xi$,
the sum $g_l(\omega, \xi) = \sum_j \beta_{j,l}(\omega)\, z_{j,l}(\xi)$ over the causal variants,
where $z_{j,l}(\xi) = (x_{j,l}(\xi) - 2p^{(c)}_{j,l})/\sqrt{2p^{(c)}_{j,l}(1-p^{(c)}_{j,l})}$ is
the standardized genotype (`standardizedGenotype`). -/
def Model.geneticValue {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) (ξ : Ξ) : ℝ :=
  ∑ j, D.beta j ω l * standardizedGenotype (D.pc j l) (D.x j l ξ)

/-- **Phenotype.** For a population $l$, an effect draw $\omega$ and an individual $\xi$, the value
$y_l(\omega, \xi) = g_l(\omega, \xi) + e_l(\xi)$: the genetic value plus the residual. -/
def Model.phenotype {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) (ξ : Ξ) : ℝ :=
  D.geneticValue l ω ξ + D.residual l ξ

/-- **Polygenic score.** For a population $l$, an effect draw $\omega$ and an individual $\xi$,
the value $S_l(\omega, \xi) = \sum_k w_k(\omega)\, d_{k,l}(\xi)$ over the score SNPs: the
weights $w_k$ of population $0$ applied to the minor-allele counts of population $l$. -/
def Model.score {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) (ξ : Ξ) : ℝ :=
  ∑ k, D.weight ω k * D.dosage k l ξ

/-- **Score–phenotype covariance at a draw.** For a population $l$ and an effect draw $\omega$,
the covariance under $\nu_l$ of $S_l(\omega, \cdot)$ and $y_l(\omega, \cdot)$, with $\omega$
held fixed; its integrals are taken to be $0$ for non-integrable integrands. -/
def Model.scoreCovariance {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) : ℝ :=
  covariance (D.score l ω) (D.phenotype l ω) (D.ν l)

/-- **Score variance at a draw.** For a population $l$ and an effect draw $\omega$, the variance
under $\nu_l$ of $S_l(\omega, \cdot)$, with $\omega$ held fixed, taken to be $0$ when it is
infinite. -/
def Model.scoreVariance {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) : ℝ :=
  variance (D.score l ω) (D.ν l)

/-- **Squared score–phenotype correlation at a draw.** For a population $l$ and an effect draw
$\omega$, the quotient $\operatorname{cov}(S_l, y_l)^2 /
\bigl(\operatorname{var}(S_l)\operatorname{var}(y_l)\bigr)$ of the covariance and variances
under $\nu_l$ at that draw (`scoreCovariance` and `scoreVariance`), taken to be $0$ when the
denominator is $0$. -/
def Model.accuracySq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) : ℝ :=
  D.scoreCovariance l ω ^ 2 /
    (D.scoreVariance l ω * variance (D.phenotype l ω) (D.ν l))

/-- Relative accuracy across ancestries in the idealized marginal-weight model.
The weights are the population-1 marginal regression coefficients, without estimation noise.
Expected genetic variance is `h l ^ 2`, and expected phenotype variance is one, with residual
variance `1 - h l ^ 2`. Conditional phenotype variance is not required to be one for every
Gaussian effect draw. The exact realized accuracy identity applies to any draw with unit
phenotype variances, positive score variances and nonzero baseline covariance.

Here `C l` is the expectation over effects of the conditional score–phenotype covariance, and
`V l` is the expected conditional score variance. The covariance ratio is exact. Replacing
realized covariances by their expectations is the source's approximation for realized accuracy:
no equality or error bound for that replacement is asserted.

Genome-wide significance and SNP selection specify the chosen fixed score panel, rather than
free p-value inputs. The candidate-causal-SNP replacement in Eq. (2) is a heuristic and is
outside this derived identity.

Source: Y. Wang, J. Guo, G. Ni, J. Yang, P. M. Visscher and L. Yengo,
"Theoretical and empirical quantification of the accuracy of polygenic scores in ancestry
divergent populations", Nature Communications 11 (2020), 3865, Eq. (1) and Supplementary
Note 1, Eqs. (1)–(5), https://doi.org/10.1038/s41467-020-17719-y. -/
public theorem_wanted relativeAccuracyAcrossAncestries
    (Ω Ξ : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ] (MC MT : ℕ)
    (D : Model Ω Ξ MC MT) :
    let C : Fin 2 → ℝ := fun l => ∫ ω, D.scoreCovariance l ω ∂D.μ
    let V : Fin 2 → ℝ := fun l => ∫ ω, D.scoreVariance l ω ∂D.μ
    (∀ k ω, D.weight ω k =
      covariance (D.dosage k 0) (D.phenotype 0 ω) (D.ν 0) /
        variance (D.dosage k 0) (D.ν 0)) ∧
    (∀ l, (∫ ω, variance (D.geneticValue l ω) (D.ν l) ∂D.μ) = D.h l ^ 2 ∧
      (∫ ω, variance (D.phenotype l ω) (D.ν l) ∂D.μ) = 1) ∧
    (0 < C 0 ∧ ∀ l, 0 < V l) ∧
    (∀ ω, (∀ l, variance (D.phenotype l ω) (D.ν l) = 1) →
      (∀ l, 0 < D.scoreVariance l ω) → D.scoreCovariance 0 ω ≠ 0 →
      D.accuracySq 1 ω / D.accuracySq 0 ω =
        (D.scoreCovariance 1 ω / D.scoreCovariance 0 ω) ^ 2 *
          (D.scoreVariance 0 ω / D.scoreVariance 1 ω)) ∧
    C 1 / C 0 = D.ρ * (D.h 1 / D.h 0) * taggingRatio MC MT D.p D.r

end

end WantedExt.Biology.RelativeAccuracyWanted
