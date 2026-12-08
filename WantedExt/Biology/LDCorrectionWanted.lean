/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public section

namespace WantedExt.Biology.LDCorrectionWanted

open MeasureTheory ProbabilityTheory

/-- The joint-regression map `S_GG⁻¹ S_GA` for the fixed genotyped SNP subset `G`.
The inverse is totalized; invertibility is required in the wanted statement. -/
noncomputable def regressionMap {M M_G : ℕ} (G : Fin M_G ↪ Fin M)
    (S : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M_G) (Fin M) ℝ :=
  (S.submatrix G G)⁻¹ * S.submatrix G id

/-- The normalized Frobenius product of equally shaped real matrices.
Real division and square root retain their totalized values at degenerate inputs. -/
noncomputable def tau {M M_G : ℕ} (A B : Matrix (Fin M_G) (Fin M) ℝ) : ℝ :=
  Matrix.trace (A * B.transpose) /
    Real.sqrt (Matrix.trace (A * A.transpose) * Matrix.trace (B * B.transpose))

/-- Correlation of random effect vectors, defined by their expected dot products. -/
noncomputable def geneticCorrelation {Ω : Type*} [MeasurableSpace Ω] {M_G : ℕ}
    (μ : Measure Ω) (g₁ g₂ : Ω → Fin M_G → ℝ) : ℝ :=
  (∫ ω, dotProduct (g₁ ω) (g₂ ω) ∂μ) /
    Real.sqrt ((∫ ω, dotProduct (g₁ ω) (g₁ ω) ∂μ) *
      (∫ ω, dotProduct (g₂ ω) (g₂ ω) ∂μ))

/-- **LD correction of cross-population genetic correlation.** For centered Gaussian causal
effects with covariance `σₖ² I` and cross-population second moment `ρ_b σ₁ σ₂ I`, the
large-sample joint-fit effects `gₖ = S_GG,k⁻¹ S_GA,k bₖ` satisfy
`ρ_g = ρ_b * tau M₁ M₂`. A nonzero factor permits recovery by division. Reference-panel
maps give the corrected estimate `ρHat_g / tau MHat₁ MHat₂`; its absolute value does not
decrease, and equal nonzero maps give the identity correction.

The positive standard deviations make explicit the nondegeneracy implicit in defining the
correlations; nonzero regression maps alone do not suffice if a causal variance vanishes.
`HasGaussianLaw` supplies almost-everywhere measurability and square integrability, including
for each coordinate. Centering makes the stated raw second moments the within-population
covariances. Both populations and both reference panels use the same SNP embedding `G`.
The correction of an estimate requires a nonzero factor for the estimated maps themselves.

This states the exact regression-map result, rather than the source's separate LD trace-ratio
approximation, which additionally treats genotyped effects as isotropic. It makes no convergence
claim for finite-sample regression, and no claim that the raw-correlation squared-LD bias
adjustment debiases the regression-map Frobenius products.

Source: K. J. Galinsky, Y. A. Reshef, H. K. Finucane et al., "Estimating cross-population genetic
correlations of causal effect sizes", Genetic Epidemiology 43 (2019), 180–188,
https://doi.org/10.1002/gepi.22173, PMCID PMC6375794, Materials and Methods,
"Genotype-phenotype model" and "Estimating ρ_g/ρ_b". -/
public theorem_wanted ld_corrected_cross_population_correlation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M M_G : ℕ) (G : Fin M_G ↪ Fin M)
    (S₁ S₂ : Matrix (Fin M) (Fin M) ℝ)
    (hInv₁ : IsUnit (S₁.submatrix G G).det)
    (hInv₂ : IsUnit (S₂.submatrix G G).det)
    (b₁ b₂ : Ω → Fin M → ℝ) (σ₁ σ₂ ρ_b : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hGaussian₁ : HasGaussianLaw b₁ μ) (hGaussian₂ : HasGaussianLaw b₂ μ)
    (hMean₁ : ∀ i, ∫ ω, b₁ ω i ∂μ = 0)
    (hMean₂ : ∀ i, ∫ ω, b₂ ω i ∂μ = 0)
    (hMoment₁ : ∀ i j, ∫ ω, b₁ ω i * b₁ ω j ∂μ = if i = j then σ₁ ^ 2 else 0)
    (hMoment₂ : ∀ i j, ∫ ω, b₂ ω i * b₂ ω j ∂μ = if i = j then σ₂ ^ 2 else 0)
    (hCross : ∀ i j, ∫ ω, b₁ ω i * b₂ ω j ∂μ =
      if i = j then ρ_b * σ₁ * σ₂ else 0)
    (hMap₁ : regressionMap G S₁ ≠ 0) (hMap₂ : regressionMap G S₂ ≠ 0) :
    let M₁ := regressionMap G S₁
    let M₂ := regressionMap G S₂
    let g₁ := fun ω => M₁.mulVec (b₁ ω)
    let g₂ := fun ω => M₂.mulVec (b₂ ω)
    let ρ_g := geneticCorrelation μ g₁ g₂
    ρ_g = ρ_b * tau M₁ M₂ ∧
    (tau M₁ M₂ ≠ 0 → ρ_g / tau M₁ M₂ = ρ_b) ∧
    |tau M₁ M₂| ≤ 1 ∧
    (M₁ = M₂ → tau M₁ M₂ = 1 ∧ ρ_g = ρ_b ∧
      ∀ ρHat_g : ℝ, ρHat_g / tau M₁ M₂ = ρHat_g) ∧
    (∀ (SHat₁ SHat₂ : Matrix (Fin M) (Fin M) ℝ),
      IsUnit (SHat₁.submatrix G G).det → IsUnit (SHat₂.submatrix G G).det →
      let MHat₁ := regressionMap G SHat₁
      let MHat₂ := regressionMap G SHat₂
      tau MHat₁ MHat₂ ≠ 0 →
      |tau MHat₁ MHat₂| ≤ 1 ∧
      ∀ ρHat_g : ℝ,
        let ρHat_b := ρHat_g / tau MHat₁ MHat₂
        ρHat_b * tau MHat₁ MHat₂ = ρHat_g ∧
        |ρHat_g| ≤ |ρHat_b| ∧
        (MHat₁ = MHat₂ → ρHat_b = ρHat_g))

end WantedExt.Biology.LDCorrectionWanted
