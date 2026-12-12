/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.GLMReparametrization

/-!
# A two-coefficient shear of a GLM design

`shear_preserves_fits_and_statistics` exercises
both fitted models and all three statistics for a fixed nonzero upper-right block.

## References

B. Chen, R. V. Craiu, L. J. Strug and L. Sun, "The X factor: A robust and powerful approach to
X-chromosome-inclusive whole-genome association studies", Genetic Epidemiology 45 (2021), 694,
Section 2, Theorem 1 and Supporting Information Appendix A,
https://doi.org/10.1002/gepi.22422.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.GLMReparametrization

open Matrix MeasureTheory
open WantedExt.Biology.GLMReparametrizationWanted
open MathlibExt.Probability.Statistics.FisherInformation (lawOf)
open MathlibExt.Probability.Statistics.VectorInference (score)

local notation "shear" =>
  (fromBlocks 1 1 0 1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)

private theorem shear_invertible : IsUnit (shear).det := by
  simp

/-- `shear_preserves_fits_and_statistics` specializes
reparametrization invariance to two coefficients, adding the secondary column to the primary
column. It also transports the positive fitted likelihoods. -/
theorem shear_preserves_fits_and_statistics
    (n : ℕ) (ν : Measure (Fin n → ℝ))
    (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (domain : Set (Fin n → ℝ)) (g : ℝ → ℝ)
    (hOpen : IsOpen domain)
    (hNonneg : ∀ η ∈ domain, ∀ y, 0 ≤ density η y)
    (hMeasurable : ∀ η ∈ domain, Measurable (density η))
    (hProbability : ∀ η ∈ domain, IsProbabilityMeasure (lawOf ν density η))
    (hMean : ∀ η ∈ domain, ∀ i, Integrable (fun y => y i) (lawOf ν density η) ∧
      g (∫ y, y i ∂lawOf ν density η) = η i)
    (hSmooth : ∀ y, ContDiffOn ℝ 2 (fun η => Real.log (density η y)) domain)
    (X : Matrix (Fin n) (Fin 1 ⊕ Fin 1) ℝ) (hRank : Function.Injective X.mulVec)
    (y : Fin n → ℝ) (βhat βnull : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (hHatMem : βhat ∈ designDomain domain X)
    (hHatMax : IsMaxOn (fun β => Real.log (designDensity density X β y))
      (designDomain domain X) βhat)
    (hNullMem : βnull ∈ designDomain domain X ∩ primaryNull 1 1)
    (hNullMax : IsMaxOn (fun β => Real.log (designDensity density X β y))
      (designDomain domain X ∩ primaryNull 1 1) βnull)
    (hPositive : 0 < designDensity density X βhat y ∧ 0 < designDensity density X βnull y)
    (hScoreLp : ∀ β : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      β = βhat ∨ β = βnull → MemLp (score (designDensity density X) β) 2
        (lawOf ν (designDensity density X) β))
    (hInformationHat : IsUnit (informationMatrix ν density X βhat).det)
    (hInformationNull : IsUnit (informationMatrix ν density X βnull).det) :
    let βhat₂ := WithLp.toLp 2 (shear⁻¹ *ᵥ βhat.ofLp)
    let βnull₂ := WithLp.toLp 2 (shear⁻¹ *ᵥ βnull.ofLp)
    βhat₂ ∈ designDomain domain (X * shear) ∧
      IsMaxOn (fun β => Real.log (designDensity density (X * shear) β y))
        (designDomain domain (X * shear)) βhat₂ ∧
      βnull₂ ∈ designDomain domain (X * shear) ∩ primaryNull 1 1 ∧
      IsMaxOn (fun β => Real.log (designDensity density (X * shear) β y))
        (designDomain domain (X * shear) ∩ primaryNull 1 1) βnull₂ ∧
      likelihoodRatioStat density X y βhat βnull =
        likelihoodRatioStat density (X * shear) y βhat₂ βnull₂ ∧
      waldStat ν density X βhat = waldStat ν density (X * shear) βhat₂ ∧
      scoreStat ν density X y βnull = scoreStat ν density (X * shear) y βnull₂ ∧
      0 < designDensity density (X * shear) βhat₂ y ∧
      0 < designDensity density (X * shear) βnull₂ y := by
  have hRank₂ : Function.Injective (X * shear).mulVec := by
    intro a b hab
    have h : shear *ᵥ a = shear *ᵥ b := hRank (by simpa only [mulVec_mulVec] using hab)
    have := congrArg (fun v => shear⁻¹ *ᵥ v) h
    simpa only [mulVec_mulVec, nonsing_inv_mul shear shear_invertible, one_mulVec] using this
  have h := association_statistics_eq n 2 1 (by norm_num) ν density domain g hOpen hNonneg
    hMeasurable hProbability hMean hSmooth X (X * shear) hRank hRank₂ shear
    (by rfl) shear_invertible rfl y βhat βnull hHatMem hHatMax hNullMem hNullMax
    hPositive hScoreLp hInformationHat hInformationNull
  rcases h with ⟨hHatMem₂, hHatMax₂, hNullMem₂, hNullMax₂, hLR, hWald, hScore⟩
  have hDensity (β : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
      designDensity density (X * shear) (WithLp.toLp 2 (shear⁻¹ *ᵥ β.ofLp)) =
        designDensity density X β := by
    simp [designDensity, MathlibExt.Probability.Statistics.GLM.glmPredictor,
      mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv shear shear_invertible]
  exact ⟨hHatMem₂, hHatMax₂, hNullMem₂, hNullMax₂, hLR, hWald, hScore,
    by simpa only [hDensity] using hPositive.1, by simpa only [hDensity] using hPositive.2⟩

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.GLMReparametrization
