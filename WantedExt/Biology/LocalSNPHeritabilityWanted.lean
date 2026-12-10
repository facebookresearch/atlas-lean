/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.LocalSNPHeritabilityWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The four Moore–Penrose equations for a real LD matrix and its pseudoinverse. -/
def IsMoorePenroseInverse {p : ℕ} (V D : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  V * D * V = V ∧ D * V * D = D ∧ (V * D).transpose = V * D ∧
    (D * V).transpose = D * V

/-- For natural numbers `n` and `r`, a real `p × p` matrix `A` and a vector `b ∈ ℝᵖ`, the
number `(n bᵀ A b - r) / (n - r)`, taken to be `0` when `n = r`. Shi, Kichaev and Pasaniuc's
estimator of local SNP heritability is this number with `A = V⁻¹` for an invertible LD matrix
`V` and `r = p` (their Equation 5), or, for an LD matrix `V` of rank `q`, with `A` the
Moore–Penrose inverse of `V` and `r = q`. -/
noncomputable def heritabilityEstimator {p : ℕ} (n r : ℕ)
    (A : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) : ℝ :=
  ((n : ℝ) * A.toQuadraticForm' b - r) / ((n : ℝ) - r)

/-- For natural numbers `n` and `p` and a real `h`, the number
`(n / (n - p))² (2p(1 - h)/n + 4h)(1 - h)/n`, taken to be `0` when `n = p` or `n = 0`.
Shi, Kichaev and Pasaniuc give it (their Equation 6, with `h` the local heritability, written
`h²` there) as the variance of their estimator under the normal approximation of the marginal
effect estimates. -/
noncomputable def heritabilityVariance (n p : ℕ) (h : ℝ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - p)) ^ 2 *
    (2 * (p : ℝ) * (1 - h) / n + 4 * h) * (1 - h) / n

/-- Unbiased local SNP heritability from marginal GWAS effects under the stated joint
Gaussian approximation. The fixed effect vector is `β`, the standardized-genotype LD
covariance matrix is `V`, and local heritability is `V.toQuadraticForm' β = βᵀ V β`.
Positive semidefiniteness and unit diagonal encode an LD correlation matrix; heritability
lies in `[0,1]`, so environmental variance is `1 - V.toQuadraticForm' β`.

The approximation is taken as an exact model hypothesis: `B` is jointly Gaussian with
mean `V β` and covariance `(1 - βᵀ V β) / n` times `V`. For invertible `V`, the quadratic
form has expectation `p * (1 - h²) / n + h²`; subtracting the noise contribution and
rescaling gives an unbiased estimator with the stated Gaussian variance. Its variance
formula tends to `2 * p / (n - p)²` as heritability tends to zero. For rank `q < p`, a
matrix satisfying all four Moore–Penrose equations has `trace (D * V) = q`, and replacing
the inverse by `D` and `p` by `q` again gives an unbiased estimator.

Sample size is positive, and denominators are required to be nonzero: `n ≠ p` and,
for the rank-deficient estimator, `n ≠ q`. These are the domain conditions for the
displayed source estimators; no finite-sample claim outside the Gaussian model is made.

Source: H. Shi, G. Kichaev and B. Pasaniuc, "Contrasting the genetic architecture of
30 complex traits from summary association data", American Journal of Human Genetics
99 (2016), 139–153, Material and Methods, Equations (1)–(6) and "Accounting for Rank
Deficiencies in LD", https://doi.org/10.1016/j.ajhg.2016.05.013. -/
public theorem_wanted localSNPHeritability_unbiased
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ) (hn : 0 < n)
    (V : Matrix (Fin p) (Fin p) ℝ) (β : Fin p → ℝ) (B : Ω → Fin p → ℝ)
    (hV : V.PosSemidef) (hdiag : ∀ j, V j j = 1)
    (hheritability : 0 ≤ V.toQuadraticForm' β ∧ V.toQuadraticForm' β ≤ 1)
    (hGaussian : HasGaussianLaw B μ)
    (hmean : ∀ j, (∫ ω, B ω j ∂μ) = V.mulVec β j)
    (hcov : ∀ j k, covariance (fun ω => B ω j) (fun ω => B ω k) μ =
      (1 - V.toQuadraticForm' β) / n * V j k) :
    (∀ (hInvertible : V.det ≠ 0),
      (∫ ω, V⁻¹.toQuadraticForm' (B ω) ∂μ) =
        (p : ℝ) * (1 - V.toQuadraticForm' β) / n + V.toQuadraticForm' β ∧
      (∀ (hnp : n ≠ p),
        (∫ ω, heritabilityEstimator n p V⁻¹ (B ω) ∂μ) = V.toQuadraticForm' β ∧
        variance (fun ω => heritabilityEstimator n p V⁻¹ (B ω)) μ =
          heritabilityVariance n p (V.toQuadraticForm' β))) ∧
    (n ≠ p → Tendsto (heritabilityVariance n p) (𝓝 0)
      (𝓝 (2 * (p : ℝ) / ((n : ℝ) - p) ^ 2))) ∧
    (∀ (q : ℕ) (D : Matrix (Fin p) (Fin p) ℝ),
      q < p → V.rank = q → n ≠ q → IsMoorePenroseInverse V D →
      (D * V).trace = (q : ℝ) ∧
        (∫ ω, heritabilityEstimator n q D (B ω) ∂μ) = V.toQuadraticForm' β)

end WantedExt.Biology.LocalSNPHeritabilityWanted
