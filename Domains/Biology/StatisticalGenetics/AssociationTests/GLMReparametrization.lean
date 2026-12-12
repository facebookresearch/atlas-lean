/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GLM.Basic
public import MathlibExt.Probability.Statistics.VectorInference
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# GLM association statistics under reparametrization

The definitions `WantedExt.Biology.GLMReparametrizationWanted.designDensity`,
`WantedExt.Biology.GLMReparametrizationWanted.designDomain`,
`WantedExt.Biology.GLMReparametrizationWanted.primaryNull`,
`WantedExt.Biology.GLMReparametrizationWanted.informationMatrix`,
`WantedExt.Biology.GLMReparametrizationWanted.likelihoodRatioStat`,
`WantedExt.Biology.GLMReparametrizationWanted.waldStat`, and
`WantedExt.Biology.GLMReparametrizationWanted.scoreStat` describe the fitted models and
association statistics.

## Main results

* `WantedExt.Biology.GLMReparametrizationWanted.association_statistics_eq` states invariance
  under an invertible block upper-triangular change of design.

## References

B. Chen, R. V. Craiu, L. J. Strug and L. Sun, "The X factor: A robust and powerful approach to
X-chromosome-inclusive whole-genome association studies", Genetic Epidemiology 45 (2021), 694,
Section 2, Theorem 1 and Supporting Information Appendix A,
https://doi.org/10.1002/gepi.22422.
-/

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

private theorem predictor_transport {n s q : ℕ}
    (X : Matrix (Fin n) (Fin s ⊕ Fin q) ℝ)
    (T : Matrix (Fin s ⊕ Fin q) (Fin s ⊕ Fin q) ℝ)
    (hT : IsUnit T.det) (β : EuclideanSpace ℝ (Fin s ⊕ Fin q)) :
    glmPredictor (X * T) 0 (T⁻¹ *ᵥ β.ofLp) = glmPredictor X 0 β.ofLp := by
  simp only [glmPredictor, add_zero, mulVec_mulVec, Matrix.mul_assoc,
    mul_nonsing_inv T hT, Matrix.mul_one]

private theorem null_mul {s q : ℕ}
    (T : Matrix (Fin s ⊕ Fin q) (Fin s ⊕ Fin q) ℝ)
    (hT : T.toBlocks₂₁ = 0) (β : EuclideanSpace ℝ (Fin s ⊕ Fin q))
    (hβ : β ∈ primaryNull s q) :
    WithLp.toLp 2 (T *ᵥ β.ofLp) ∈ primaryNull s q := by
  intro j
  change (T *ᵥ β.ofLp) (Sum.inr j) = 0
  rw [← fromBlocks_toBlocks T, hT]
  simp only [primaryNull, Set.mem_ofPred_eq, mulVec, dotProduct, Fintype.sum_sum_type,
    fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    fromBlocks_apply₂₂, zero_add] at hβ ⊢
  exact Finset.sum_eq_zero fun k _ => by rw [hβ k, mul_zero]

private theorem inverse_triangular {s q : ℕ}
    (T : Matrix (Fin s ⊕ Fin q) (Fin s ⊕ Fin q) ℝ)
    (hT : T.toBlocks₂₁ = 0) (hInv : IsUnit T.det) :
    T⁻¹.toBlocks₂₁ = 0 := by
  have hB : fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ 0 T.toBlocks₂₂ = T := by
    rw [← hT, fromBlocks_toBlocks]
  have hU : IsUnit T := (isUnit_iff_isUnit_det T).mpr hInv
  rw [← hB, isUnit_fromBlocks_zero₂₁] at hU
  have hAD : IsUnit T.toBlocks₁₁ ↔ IsUnit T.toBlocks₂₂ := iff_of_true hU.1 hU.2
  rw [← hB, inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ hAD]
  rfl

private theorem score_transport {n s q : ℕ}
    (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (domain : Set (Fin n → ℝ)) (hOpen : IsOpen domain)
    (hSmooth : ∀ y, ContDiffOn ℝ 2 (fun η => Real.log (density η y)) domain)
    (X : Matrix (Fin n) (Fin s ⊕ Fin q) ℝ)
    (T : Matrix (Fin s ⊕ Fin q) (Fin s ⊕ Fin q) ℝ)
    (hT : IsUnit T.det) (β : EuclideanSpace ℝ (Fin s ⊕ Fin q))
    (hβ : β ∈ designDomain domain X) (y : Fin n → ℝ) :
    (score (designDensity density (X * T)) (WithLp.toLp 2 (T⁻¹ *ᵥ β.ofLp)) y).ofLp =
      Tᵀ *ᵥ (score (designDensity density X) β y).ofLp := by
  let β₂ : EuclideanSpace ℝ (Fin s ⊕ Fin q) := WithLp.toLp 2 (T⁻¹ *ᵥ β.ofLp)
  let A := (Matrix.toEuclideanLin T).toContinuousLinearMap
  have hA (b : EuclideanSpace ℝ (Fin s ⊕ Fin q)) :
      A b = WithLp.toLp 2 (T *ᵥ b.ofLp) := rfl
  have hAt : A β₂ = β := by
    apply WithLp.ofLp_injective
    simp [hA, β₂, mulVec_mulVec, mul_nonsing_inv T hT]
  let P := (Matrix.toLin' X).toContinuousLinearMap.comp
    (EuclideanSpace.equiv (Fin s ⊕ Fin q) ℝ).toContinuousLinearMap
  have hP (b : EuclideanSpace ℝ (Fin s ⊕ Fin q)) : P b = glmPredictor X 0 b.ofLp := by
    simp only [P, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, glmPredictor, add_zero]
    congr 1
  have hDiff : DifferentiableAt ℝ (fun b => Real.log (designDensity density X b y)) β := by
    have h := ((hSmooth y).differentiableOn (by norm_num)).differentiableAt
      (hOpen.mem_nhds hβ)
    rw [← hP β] at h
    simpa only [Function.comp_def, hP, designDensity] using h.comp β P.differentiableAt
  have hDiff' := hDiff
  rw [← hAt] at hDiff'
  have hC := hDiff'.hasGradientAt.hasFDerivAt.comp β₂ A.hasFDerivAt
  have hG : HasGradientAt (fun b => Real.log (designDensity density (X * T) b y))
      (WithLp.toLp 2 (Tᵀ *ᵥ (score (designDensity density X) β y).ofLp)) β₂ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hC using 1
    · funext b
      simp [designDensity, glmPredictor, hA, mulVec_mulVec]
    · rw [hAt]
      ext v
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        hA, score, PiLp.inner_apply, RCLike.inner_apply,
        starRingEnd_apply, star_trivial]
      change v.ofLp ⬝ᵥ
        (Tᵀ *ᵥ (gradient (fun b => Real.log (designDensity density X b y)) β).ofLp) =
        (T *ᵥ v.ofLp) ⬝ᵥ (gradient (fun b => Real.log (designDensity density X b y)) β).ofLp
      rw [dotProduct_mulVec, vecMul_transpose]
  exact congrArg WithLp.ofLp hG.gradient

private theorem information_representation {n s q : ℕ}
    (ν : Measure (Fin n → ℝ)) (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin s ⊕ Fin q) ℝ) (β : EuclideanSpace ℝ (Fin s ⊕ Fin q)) :
    Matrix.toEuclideanLin (informationMatrix ν density X β) =
      (fisherInformation ν (designDensity density X) β).toLinearMap := by
  apply Matrix.toEuclideanLin.symm.injective
  ext j k
  simp [informationMatrix, Matrix.toLpLin, LinearMap.toMatrix']

private theorem information_transport {n s q : ℕ}
    (ν : Measure (Fin n → ℝ)) (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (domain : Set (Fin n → ℝ)) (hOpen : IsOpen domain)
    (hSmooth : ∀ y, ContDiffOn ℝ 2 (fun η => Real.log (density η y)) domain)
    (X : Matrix (Fin n) (Fin s ⊕ Fin q) ℝ)
    (T : Matrix (Fin s ⊕ Fin q) (Fin s ⊕ Fin q) ℝ)
    (hT : IsUnit T.det) (β : EuclideanSpace ℝ (Fin s ⊕ Fin q))
    (hβ : β ∈ designDomain domain X)
    (hLp : MemLp (score (designDensity density X) β) 2
      (lawOf ν (designDensity density X) β)) :
    informationMatrix ν density (X * T) (WithLp.toLp 2 (T⁻¹ *ᵥ β.ofLp)) =
      Tᵀ * informationMatrix ν density X β * T := by
  let β₂ : EuclideanSpace ℝ (Fin s ⊕ Fin q) := WithLp.toLp 2 (T⁻¹ *ᵥ β.ofLp)
  let L := Matrix.toEuclideanLin T
  let Lt := Matrix.toEuclideanLin Tᵀ
  have hAdj : Lt = LinearMap.adjoint L := by
    simpa [Lt, L] using Matrix.toEuclideanLin_conjTranspose_eq_adjoint T
  have hLaw : lawOf ν (designDensity density (X * T)) β₂ =
      lawOf ν (designDensity density X) β := by
    have hd : designDensity density (X * T) β₂ = designDensity density X β := by
      simpa only [designDensity, β₂, WithLp.ofLp_toLp] using
        congrArg density (predictor_transport X T hT β)
    simp only [lawOf, hd]
  have hScore : score (designDensity density (X * T)) β₂ =
      fun y => Lt (score (designDensity density X) β y) := by
    funext y
    apply WithLp.ofLp_injective
    exact score_transport density domain hOpen hSmooth X T hT β hβ y
  have hLp₂ : MemLp (score (designDensity density (X * T)) β₂) 2
      (lawOf ν (designDensity density (X * T)) β₂) := by
    rw [hLaw, hScore]
    exact Lt.toContinuousLinearMap.comp_memLp' hLp
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (informationMatrix ν density (X * T) β₂) =
    Matrix.toLpLin 2 2 (Tᵀ * informationMatrix ν density X β * T)
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rw [information_representation, information_representation]
  apply LinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  change inner ℝ (fisherInformation ν (designDensity density (X * T)) β₂ u) v =
    inner ℝ (Lt (fisherInformation ν (designDensity density X) β (L u))) v
  rw [MathlibExt.Probability.Statistics.VectorInference.inner_fisherInformation_apply hLp₂]
  rw [hAdj, LinearMap.adjoint_inner_left,
    MathlibExt.Probability.Statistics.VectorInference.inner_fisherInformation_apply hLp]
  simp only [hLaw, hScore, hAdj, LinearMap.adjoint_inner_left]

private theorem quadratic_congruence {q : ℕ} (C S : Matrix (Fin q) (Fin q) ℝ)
    (hS : IsUnit S.det) (b : Fin q → ℝ) :
    (S *ᵥ b) ⬝ᵥ ((S * C * Sᵀ)⁻¹ *ᵥ (S *ᵥ b)) = b ⬝ᵥ (C⁻¹ *ᵥ b) := by
  simp only [Matrix.mul_inv_rev, ← mulVec_mulVec]
  have hCancel (v : Fin q → ℝ) : S⁻¹ *ᵥ (S *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul S hS, one_mulVec]
  rw [hCancel, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mul_nonsing_inv Sᵀ (isUnit_det_transpose S hS), one_mulVec, dotProduct_comm]

private theorem wald_transport {n s q : ℕ}
    (ν : Measure (Fin n → ℝ)) (density : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin s ⊕ Fin q) ℝ)
    (T : Matrix (Fin s ⊕ Fin q) (Fin s ⊕ Fin q) ℝ)
    (hT : T.toBlocks₂₁ = 0) (hInv : IsUnit T.det)
    (β : EuclideanSpace ℝ (Fin s ⊕ Fin q))
    (hI : informationMatrix ν density (X * T) (WithLp.toLp 2 (T⁻¹ *ᵥ β.ofLp)) =
      Tᵀ * informationMatrix ν density X β * T) :
    waldStat ν density X β =
      waldStat ν density (X * T) (WithLp.toLp 2 (T⁻¹ *ᵥ β.ofLp)) := by
  let R := T⁻¹
  let C := (informationMatrix ν density X β)⁻¹
  have hR : R.toBlocks₂₁ = 0 := inverse_triangular T hT hInv
  have hB : fromBlocks R.toBlocks₁₁ R.toBlocks₁₂ 0 R.toBlocks₂₂ = R := by
    rw [← hR, fromBlocks_toBlocks]
  have hU : IsUnit R := (isUnit_iff_isUnit_det R).mpr (isUnit_nonsing_inv_det T hInv)
  rw [← hB, isUnit_fromBlocks_zero₂₁] at hU
  have hS : IsUnit R.toBlocks₂₂.det := (isUnit_iff_isUnit_det _).mp hU.2
  have hCov : (informationMatrix ν density (X * T)
      (WithLp.toLp 2 (T⁻¹ *ᵥ β.ofLp)))⁻¹ = R * C * Rᵀ := by
    rw [hI, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv]
    exact (Matrix.mul_assoc _ _ _).symm
  have hSub : (R * C * Rᵀ).toBlocks₂₂ = R.toBlocks₂₂ * C.toBlocks₂₂ * R.toBlocks₂₂ᵀ := by
    calc
      _ = (fromBlocks R.toBlocks₁₁ R.toBlocks₁₂ 0 R.toBlocks₂₂ *
          fromBlocks C.toBlocks₁₁ C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂ *
          (fromBlocks R.toBlocks₁₁ R.toBlocks₁₂ 0 R.toBlocks₂₂)ᵀ).toBlocks₂₂ := by
        rw [hB, fromBlocks_toBlocks]
      _ = _ := by simp [fromBlocks_transpose, fromBlocks_multiply]
  have hPrimary (v : Fin s ⊕ Fin q → ℝ) :
      (fun j => (R *ᵥ v) (Sum.inr j)) = R.toBlocks₂₂ *ᵥ (fun j => v (Sum.inr j)) := by
    funext j
    calc
      _ = (fromBlocks R.toBlocks₁₁ R.toBlocks₁₂ 0 R.toBlocks₂₂ *ᵥ v) (Sum.inr j) := by rw [hB]
      _ = _ := by simp [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks]
  change (fun j => β.ofLp (Sum.inr j)) ⬝ᵥ
      (C.toBlocks₂₂⁻¹ *ᵥ (fun j => β.ofLp (Sum.inr j))) =
    (fun j => (R *ᵥ β.ofLp) (Sum.inr j)) ⬝ᵥ
      (((informationMatrix ν density (X * T) (WithLp.toLp 2 (T⁻¹ *ᵥ β.ofLp)))⁻¹.toBlocks₂₂)⁻¹ *ᵥ
        (fun j => (R *ᵥ β.ofLp) (Sum.inr j)))
  rw [hCov, hSub, hPrimary]
  exact (quadratic_congruence C.toBlocks₂₂ R.toBlocks₂₂ hS _).symm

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
public theorem association_statistics_eq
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
    := by
  have _ := hq
  have _ := hNonneg
  have _ := hMeasurable
  have _ := hProbability
  have _ := hMean
  have _ := hRank₁
  have _ := hRank₂
  have _ := hPositive
  have _ := hInformationHat
  have _ := hInformationNull
  have hForward (β : EuclideanSpace ℝ (Fin (p - q) ⊕ Fin q)) :
      designDensity density X₂ β =
        designDensity density X₁ (WithLp.toLp 2 (T *ᵥ β.ofLp)) := by
    simp [designDensity, glmPredictor, hDesign, mulVec_mulVec]
  have hBackward (β : EuclideanSpace ℝ (Fin (p - q) ⊕ Fin q)) :
      designDensity density X₂ (WithLp.toLp 2 (T⁻¹ *ᵥ β.ofLp)) =
        designDensity density X₁ β := by
    simpa only [designDensity, WithLp.ofLp_toLp, hDesign] using
      congrArg density (predictor_transport X₁ T hInvertible β)
  have hMemForward (β : EuclideanSpace ℝ (Fin (p - q) ⊕ Fin q))
      (hβ : β ∈ designDomain domain X₂) :
      WithLp.toLp 2 (T *ᵥ β.ofLp) ∈ designDomain domain X₁ := by
    simpa [designDomain, glmPredictor, hDesign, mulVec_mulVec] using hβ
  have hMemBackward (β : EuclideanSpace ℝ (Fin (p - q) ⊕ Fin q))
      (hβ : β ∈ designDomain domain X₁) :
      WithLp.toLp 2 (T⁻¹ *ᵥ β.ofLp) ∈ designDomain domain X₂ := by
    simpa only [designDomain, Set.mem_ofPred_eq, WithLp.ofLp_toLp, hDesign,
      predictor_transport X₁ T hInvertible β] using hβ
  refine ⟨hMemBackward βhat hHatMem, ?_,
    ⟨hMemBackward βnull hNullMem.1,
      null_mul T⁻¹ (inverse_triangular T hTriangular hInvertible) βnull hNullMem.2⟩,
    ?_, ?_, ?_, ?_⟩
  · intro β hβ
    change Real.log (designDensity density X₂ β y) ≤
      Real.log (designDensity density X₂ (WithLp.toLp 2 (T⁻¹ *ᵥ βhat.ofLp)) y)
    rw [congrFun (hForward β) y, congrFun (hBackward βhat) y]
    exact hHatMax (hMemForward β hβ)
  · intro β hβ
    change Real.log (designDensity density X₂ β y) ≤
      Real.log (designDensity density X₂ (WithLp.toLp 2 (T⁻¹ *ᵥ βnull.ofLp)) y)
    rw [congrFun (hForward β) y, congrFun (hBackward βnull) y]
    exact hNullMax ⟨hMemForward β hβ.1, null_mul T hTriangular β hβ.2⟩
  · simp only [likelihoodRatioStat, hBackward]
  · rw [hDesign]
    exact wald_transport ν density X₁ T hTriangular hInvertible βhat
      (information_transport ν density domain hOpen hSmooth X₁ T hInvertible βhat
        hHatMem (hScoreLp βhat (Or.inl rfl)))
  · have hS := score_transport density domain hOpen hSmooth X₁ T hInvertible βnull hNullMem.1 y
    have hI := information_transport ν density domain hOpen hSmooth X₁ T hInvertible
      βnull hNullMem.1 (hScoreLp βnull (Or.inr rfl))
    simp only [scoreStat, hDesign, hS, hI, Matrix.mul_inv_rev, ← mulVec_mulVec]
    have hCancel (v : Fin (p - q) ⊕ Fin q → ℝ) : (Tᵀ)⁻¹ *ᵥ (Tᵀ *ᵥ v) = v := by
      rw [mulVec_mulVec, nonsing_inv_mul Tᵀ (isUnit_det_transpose T hInvertible), one_mulVec]
    rw [hCancel]
    have hQ (u v : Fin (p - q) ⊕ Fin q → ℝ) :
        (Tᵀ *ᵥ u) ⬝ᵥ (T⁻¹ *ᵥ v) = u ⬝ᵥ v := by
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
        mul_nonsing_inv T hInvertible, one_mulVec, dotProduct_comm]
    rw [hQ]

end WantedExt.Biology.GLMReparametrizationWanted
