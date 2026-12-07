/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.GLM.Basic
public import MathlibExt.Probability.Statistics.VectorInference
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.GLMReparametrizationWanted

open Matrix MeasureTheory
open MathlibExt.Probability.Statistics.GLM (glmPredictor)
open MathlibExt.Probability.Statistics.FisherInformation (lawOf)
open MathlibExt.Probability.Statistics.VectorInference (score fisherInformation)

/-- A common response density parametrized by the linear predictor, with zero offset. -/
def designDensity {n : ℕ} {κ : Type*} [Fintype κ]
    (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) κ ℝ)
    (β : EuclideanSpace ℝ κ) : (Fin n → ℝ) → ℝ :=
  density (glmPredictor X 0 β.ofLp)

/-- Coefficients whose linear predictor belongs to the model's predictor domain. -/
def designDomain {n : ℕ} {κ : Type*} [Fintype κ]
    (domain : Set (Fin n → ℝ)) (X : Matrix (Fin n) κ ℝ) : Set (EuclideanSpace ℝ κ) :=
  {β | glmPredictor X 0 β.ofLp ∈ domain}

/-- The composite null: all primary coefficients vanish; secondary coefficients are free. -/
def primaryNull (s q : ℕ) : Set (EuclideanSpace ℝ (Fin s ⊕ Fin q)) :=
  {β | ∀ j, β.ofLp (Sum.inr j) = 0}

/-- The Fisher information operator in the standard coordinate basis. -/
noncomputable def informationMatrix {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ν : Measure (Fin n → ℝ)) (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) κ ℝ) (β : EuclideanSpace ℝ κ) : Matrix κ κ ℝ :=
  fun j k => (fisherInformation ν (designDensity density X) β
    (WithLp.toLp 2 (Pi.single k 1))).ofLp j

/-- Twice the log-likelihood difference between the full and restricted fits. -/
noncomputable def likelihoodRatioStat {n : ℕ} {κ : Type*} [Fintype κ]
    (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) κ ℝ)
    (y : Fin n → ℝ) (βhat βnull : EuclideanSpace ℝ κ) : ℝ :=
  2 * (Real.log (designDensity density X βhat y) -
    Real.log (designDensity density X βnull y))

/-- The primary-coefficient Wald quadratic form, using the primary block of the inverse
full Fisher information at the unrestricted fit. -/
noncomputable def waldStat {n s q : ℕ} (ν : Measure (Fin n → ℝ))
    (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin s ⊕ Fin q) ℝ)
    (βhat : EuclideanSpace ℝ (Fin s ⊕ Fin q)) : ℝ :=
  let b := fun j => βhat.ofLp (Sum.inr j)
  let covariance := (informationMatrix ν density X βhat)⁻¹
  b ⬝ᵥ ((covariance.submatrix Sum.inr Sum.inr)⁻¹ *ᵥ b)

/-- The score quadratic form at the restricted fit. When the secondary score vanishes, as it
does at an interior restricted maximum, this equals the efficient score statistic for the
primary coefficients; that fact is not proved here. -/
noncomputable def scoreStat {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ν : Measure (Fin n → ℝ)) (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) κ ℝ) (y : Fin n → ℝ) (βnull : EuclideanSpace ℝ κ) : ℝ :=
  let u := (score (designDensity density X) βnull y).ofLp
  u ⬝ᵥ ((informationMatrix ν density X βnull)⁻¹ *ᵥ u)

/-- **Invariance of GLM association tests under block upper-triangular reparametrization.**
For two full-column-rank designs, partition the columns into `p - q` secondary columns
(including any intercept) and `q` primary columns. If `X₂ = X₁ T` for an invertible `T` with
zero lower-left block, the likelihood-ratio, Wald and score statistics for zero primary
coefficients agree. The upper-right block is arbitrary: the new primary columns may include
any combination of the old secondary columns.

The common joint response density depends on coefficients through `X β`; `hMean` records
`g(E[Yᵢ]) = (X β)ᵢ` for the same fixed link. This likelihood formulation also permits other
regular predictor-parametrized response families. The regularity conditions make explicit
when the statistics are defined: an open predictor domain, twice continuously differentiable
log densities, square-integrable scores, nonsingular information, and existing interior full
and restricted MLEs with positive likelihood. Fits for the second design are the transported
MLEs `T⁻¹ βhat` and `T⁻¹ βnull`; the conclusion also records that they are MLEs for the same
full and null models. No uniqueness or existence of an MLE is asserted without hypotheses.

Source: B. Chen, R. V. Craiu, L. J. Strug and L. Sun, "The X factor: A robust and powerful
approach to X-chromosome-inclusive whole-genome association studies", Genetic Epidemiology
45 (2021), 694, Section 2, Theorem 1 and Supporting Information Appendix A,
https://doi.org/10.1002/gepi.22422. -/
theorem_wanted association_statistics_eq
    (n p q : ℕ) (hq : q ≤ p)
    (ν : Measure (Fin n → ℝ)) (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (domain : Set (Fin n → ℝ)) (g : ℝ → ℝ)
    (hOpen : IsOpen domain)
    (hNonneg : ∀ η ∈ domain, ∀ y, 0 ≤ density η y)
    (hMeasurable : ∀ η ∈ domain, Measurable (density η))
    (hProbability : ∀ η ∈ domain, IsProbabilityMeasure (lawOf ν density η))
    (hMean : ∀ η ∈ domain, ∀ i, Integrable (fun y => y i) (lawOf ν density η) ∧
      g (∫ y, y i ∂lawOf ν density η) = η i)
    (hSmooth : ∀ y, ContDiffOn ℝ 2 (fun η => Real.log (density η y)) domain)
    (X₁ X₂ : Matrix (Fin n) (Fin (p - q) ⊕ Fin q) ℝ)
    (hRank₁ : Function.Injective X₁.mulVec) (hRank₂ : Function.Injective X₂.mulVec)
    (T : Matrix (Fin (p - q) ⊕ Fin q) (Fin (p - q) ⊕ Fin q) ℝ)
    (hTriangular : T.toBlocks₂₁ = 0) (hInvertible : IsUnit T.det)
    (hDesign : X₂ = X₁ * T)
    (y : Fin n → ℝ) (βhat βnull : EuclideanSpace ℝ (Fin (p - q) ⊕ Fin q))
    (hHatMem : βhat ∈ designDomain domain X₁)
    (hHatMax : IsMaxOn (fun β => Real.log (designDensity density X₁ β y))
      (designDomain domain X₁) βhat)
    (hNullMem : βnull ∈ designDomain domain X₁ ∩ primaryNull (p - q) q)
    (hNullMax : IsMaxOn (fun β => Real.log (designDensity density X₁ β y))
      (designDomain domain X₁ ∩ primaryNull (p - q) q) βnull)
    (hPositive : 0 < designDensity density X₁ βhat y ∧
      0 < designDensity density X₁ βnull y)
    (hScoreLp : ∀ β : EuclideanSpace ℝ (Fin (p - q) ⊕ Fin q),
      β = βhat ∨ β = βnull → MemLp (score (designDensity density X₁) β) 2
        (lawOf ν (designDensity density X₁) β))
    (hInformationHat : IsUnit (informationMatrix ν density X₁ βhat).det)
    (hInformationNull : IsUnit (informationMatrix ν density X₁ βnull).det) :
    let βhat₂ : EuclideanSpace ℝ (Fin (p - q) ⊕ Fin q) :=
      WithLp.toLp 2 (T⁻¹ *ᵥ βhat.ofLp)
    let βnull₂ : EuclideanSpace ℝ (Fin (p - q) ⊕ Fin q) :=
      WithLp.toLp 2 (T⁻¹ *ᵥ βnull.ofLp)
    βhat₂ ∈ designDomain domain X₂ ∧
      IsMaxOn (fun β => Real.log (designDensity density X₂ β y))
        (designDomain domain X₂) βhat₂ ∧
      βnull₂ ∈ designDomain domain X₂ ∩ primaryNull (p - q) q ∧
      IsMaxOn (fun β => Real.log (designDensity density X₂ β y))
        (designDomain domain X₂ ∩ primaryNull (p - q) q) βnull₂ ∧
      likelihoodRatioStat density X₁ y βhat βnull =
        likelihoodRatioStat density X₂ y βhat₂ βnull₂ ∧
      waldStat ν density X₁ βhat = waldStat ν density X₂ βhat₂ ∧
      scoreStat ν density X₁ y βnull = scoreStat ν density X₂ y βnull₂

end WantedExt.Biology.GLMReparametrizationWanted
