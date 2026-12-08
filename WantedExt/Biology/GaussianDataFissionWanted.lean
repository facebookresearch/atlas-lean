/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Domains.Biology.StatisticalGenetics.PolygenicRiskScore
public import MathlibExt.Probability.Distributions.GaussianConditioning

/-!
# Gaussian data fission of GWAS summary statistics
-/

@[expose] public section

namespace WantedExt.Biology.GaussianDataFissionWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open MathlibExt.Biology.StatisticalGenetics
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

/-- The effective training sample size `n / (1 + τ²)` for full sample size `n` and fission
parameter `τ`. -/
noncomputable def trainSize (n τ : ℝ) : ℝ := n / (1 + τ ^ 2)

/-- The effective tuning sample size `n * τ² / (1 + τ²)` for full sample size `n` and fission
parameter `τ`. -/
noncomputable def tuneSize (n τ : ℝ) : ℝ := n * τ ^ 2 / (1 + τ ^ 2)

/-- The training summary vector `B ω + √(tuneSize n τ / (trainSize n τ * n)) • D^{1/2} (G ω)`,
where `D^{1/2}` is `CFC.sqrt D` (the positive semidefinite square root when `D` is positive
semidefinite). -/
noncomputable def pseudoTrain {Ω : Type*} {m : ℕ}
    (B G : Ω → EuclideanSpace ℝ (Fin m)) (D : Matrix (Fin m) (Fin m) ℝ)
    (n τ : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  B ω + Real.sqrt (tuneSize n τ / (trainSize n τ * n)) •
    toEuclideanLin (CFC.sqrt D) (G ω)

/-- The tuning summary vector `B ω - √(trainSize n τ / (tuneSize n τ * n)) • D^{1/2} (G ω)`,
where `D^{1/2}` is `CFC.sqrt D` (the positive semidefinite square root when `D` is positive
semidefinite). -/
noncomputable def pseudoTune {Ω : Type*} {m : ℕ}
    (B G : Ω → EuclideanSpace ℝ (Fin m)) (D : Matrix (Fin m) (Fin m) ℝ)
    (n τ : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  B ω - Real.sqrt (trainSize n τ / (tuneSize n τ * n)) •
    toEuclideanLin (CFC.sqrt D) (G ω)

/-- **Gaussian data fission and pseudo-GWAS subsampling.** Independent Gaussian vectors
`V ~ N(μ, Σ)` and `Z ~ N(0, Σ)` give independent `V + τ Z ~ N(μ, (1 + τ²) Σ)` and
`V - τ⁻¹ Z ~ N(μ, (1 + τ⁻²) Σ)` for `τ > 0`.

For fixed column-standardized genotypes `X`, fixed effects `β`, and measurable Gaussian
noise `ε ~ N(0, I)`, set `y = X β + ε`. The existing single-marker least-squares estimate
`GenomicPrediction.marginalEstimate X y` equals `Xᵀ y / n` and has law `N(D β, D / n)`, where
`D = Xᵀ X / n` is `PolygenicRiskScore.ldMatrix X`. On the product extension with a standard
Gaussian measure, `Bext` lifts these estimates and the second coordinate `G` supplies an
independent draw. `pseudoTrain` and `pseudoTune` using `D` are independent with laws
`N(D β, D / nTrain)` and `N(D β, D / nTune)`, where `nTrain = trainSize n τ = n / (1 + τ²)` and
`nTune = tuneSize n τ = n τ² / (1 + τ²)`. The effective sizes are positive real numbers, sum to
`n`, and satisfy `τ² = nTune / nTrain`; no individual partition is asserted.

Replacing `D` by positive semidefinite reference LD `Dref` in the perturbations changes
residual cross-covariance from zero to `(D - Dref) / n`. This is stated for every pair of
linear functionals, as in `MetaMathlibExt.covariance_inner_of_map_eq`. It quantifies shared
noise without asserting a universal property of a tuning algorithm.

Finite Euclidean dimensions, a probability measure, measurability, positive sample count,
and positive semidefinite covariance matrices express the Gaussian model; singular
covariance matrices are allowed.

Source: L. Xu, Y. Dong, X. Zeng, Z. Bian, G. Zhou, L. Guan and H. Zhao,
"MIXPRS enables multi-population and multi-method polygenic risk scores using summary
statistics", Nature Genetics (2026), Methods, Step 1, Theorem 1 and ideal/practical
pseudo-GWAS subsampling. https://doi.org/10.1038/s41588-026-02637-4. -/
theorem_wanted gaussian_data_fission {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    (∀ (μ : EuclideanSpace ℝ (Fin m)) (S : Matrix (Fin m) (Fin m) ℝ),
      S.PosSemidef →
      ∀ (V Z : Ω → EuclideanSpace ℝ (Fin m)),
        Measurable V → Measurable Z → IndepFun V Z P →
        P.map V = multivariateGaussian μ S →
        P.map Z = multivariateGaussian 0 S →
        let F := fun ω => V ω + τ • Z ω
        let H := fun ω => V ω - τ⁻¹ • Z ω
        IndepFun F H P ∧
        P.map F = multivariateGaussian μ ((1 + τ ^ 2) • S) ∧
        P.map H = multivariateGaussian μ ((1 + (τ⁻¹) ^ 2) • S)) ∧
    (∀ (n : ℕ), 0 < n →
      ∀ (X : Matrix (Fin n) (Fin m) ℝ), LDScore.IsStandardized X →
      ∀ (β : Fin m → ℝ) (ε : Ω → EuclideanSpace ℝ (Fin n)),
        Measurable ε → P.map ε = multivariateGaussian 0 1 →
        let D := PolygenicRiskScore.ldMatrix X
        let y := fun ω => X *ᵥ β + ofLp (ε ω)
        let B := fun ω => toLp 2 (GenomicPrediction.marginalEstimate X (y ω))
        let μ := toLp 2 (D *ᵥ β)
        (∀ ω, ofLp (B ω) = (n : ℝ)⁻¹ • (Xᵀ *ᵥ y ω)) ∧
        P.map B = multivariateGaussian μ ((n : ℝ)⁻¹ • D) ∧
        0 < trainSize n τ ∧ 0 < tuneSize n τ ∧
        trainSize n τ + tuneSize n τ = n ∧
        τ ^ 2 = tuneSize n τ / trainSize n τ ∧
        (let Q := P.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1)
         let Bext := fun ω : Ω × EuclideanSpace ℝ (Fin m) => B ω.1
         let G := fun ω : Ω × EuclideanSpace ℝ (Fin m) => ω.2
         let Btrain := pseudoTrain Bext G D n τ
         let Btune := pseudoTune Bext G D n τ
         Q.map Bext = P.map B ∧
         Q.map G = multivariateGaussian 0 1 ∧ IndepFun Bext G Q ∧
         IndepFun Btrain Btune Q ∧
         Q.map Btrain = multivariateGaussian μ ((trainSize n τ)⁻¹ • D) ∧
         Q.map Btune = multivariateGaussian μ ((tuneSize n τ)⁻¹ • D) ∧
         (∀ a b : EuclideanSpace ℝ (Fin m),
           cov[fun ω => ⟪a, Btrain ω - μ⟫, fun ω => ⟪b, Btune ω - μ⟫; Q] = 0) ∧
         (∀ Dref : Matrix (Fin m) (Fin m) ℝ, Dref.PosSemidef →
           ∀ a b : EuclideanSpace ℝ (Fin m),
             cov[fun ω => ⟪a, pseudoTrain Bext G Dref n τ ω - μ⟫,
               fun ω => ⟪b, pseudoTune Bext G Dref n τ ω - μ⟫; Q] =
               ofLp a ⬝ᵥ (((n : ℝ)⁻¹ • (D - Dref)) *ᵥ ofLp b))))

end WantedExt.Biology.GaussianDataFissionWanted
