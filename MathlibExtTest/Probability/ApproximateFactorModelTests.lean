/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ApproximateFactorModel

/-! # Tests for approximate factor models -/

namespace MathlibExtTest.Probability.ApproximateFactorModel

open MeasureTheory Filter
open scoped Topology Matrix.Norms.Frobenius
open WantedExt.Probability.ApproximateFactorModelWanted

-- The general proposition unfolds to the existence of data meeting the conditions.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ) (X : ℕ → ℕ → Ω → ℝ) :
    HasApproximateFactorStructure μ r X ↔
      ∃ (d : FactorModelData Ω r) (sigmaF loadingLimit : Matrix (Fin r) (Fin r) ℝ)
        (loadingBound bound : ℝ) (tau : ℕ → ℕ → ℝ),
        FactorModelConditions μ X d sigmaF loadingLimit loadingBound bound tau :=
  Iff.rfl

-- On a probability space, the proposition of the wanted declaration is the general one.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ)
    (X : ℕ → ℕ → Ω → ℝ) :
    (IsApproximateFactorModel Ω μ r X).1 = HasApproximateFactorStructure μ r X :=
  rfl

-- Data with no factor and zero errors.
private def zeroData (Ω : Type*) : FactorModelData Ω 0 where
  factor _ _ := 0
  loading _ := 0
  error _ _ _ := 0

private theorem posDef_zero : (0 : Matrix (Fin 0) (Fin 0) ℝ).PosDef :=
  ⟨Matrix.ext fun i => i.elim0, fun x hx => absurd (Subsingleton.elim x 0) hx⟩

-- With no factor, zero observations meet every condition for any finite measure, all bounds
-- being `0`.
private theorem zeroConditions {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] :
    FactorModelConditions μ (fun _ _ _ => 0) (zeroData Ω) 0 0 0 0 (fun _ _ => 0) where
  model_equation _ _ := Eventually.of_forall fun _ => by simp [zeroData]
  matrix_equation _ _ _ _ := Eventually.of_forall fun _ => by
    ext t i
    simp [observationMatrix, errorMatrix, zeroData]
  factor_measurable _ := aestronglyMeasurable_const
  factor_fourth_moment _ := by simp [zeroData]
  factor_limit_posDef := posDef_zero
  factor_limit := (tendstoInMeasure_iff_dist).2 fun ε hε => by
    simp [Subsingleton.elim _ (0 : Matrix (Fin 0) (Fin 0) ℝ), not_le.2 hε]
  loading_bound_nonneg := le_rfl
  loading_bound _ := by simp [zeroData]
  loading_limit_posDef := posDef_zero
  loading_limit := by simp [Subsingleton.elim _ (0 : Matrix (Fin 0) (Fin 0) ℝ)]
  bound_nonneg := le_rfl
  error_integrable _ _ := integrable_zero _ _ _
  error_mean _ _ := by simp [zeroData]
  error_eighth_integrable _ _ := by simp [zeroData]
  error_eighth_moment _ _ := by simp [zeroData]
  error_products_integrable _ _ _ _ := by simp [zeroData]
  temporal_diagonal_bound _ _ _ := by simp [temporalCovariance, zeroData]
  temporal_sum_bound _ _ _ _ := by simp [temporalCovariance, zeroData]
  spatial_envelope _ _ _ := by simp [spatialCovariance, zeroData]
  spatial_sum_bound _ _ := by simp
  joint_covariance_bound _ _ _ _ := by simp [zeroData]
  centered_product_integrable _ _ _ _ := by simp [centeredErrorProduct, zeroData]
  centered_product_bound _ _ _ _ := by simp [centeredErrorProduct, zeroData]
  interaction_integrable N T _ _ := by
    have h : factorErrorEnergy (zeroData Ω) N T = fun _ => (0 : ℝ) :=
      funext fun _ => by simp [factorErrorEnergy, zeroData]
    rw [h]
    exact integrable_zero _ _ _
  interaction_bound _ _ _ _ := by simp [factorErrorEnergy, zeroData]

-- The wanted proposition can hold: on a one-point probability space, zero observations follow
-- an approximate factor model with no factor.
example : (IsApproximateFactorModel Unit (Measure.dirac ()) 0 (fun _ _ _ => 0)).1 :=
  (IsApproximateFactorModel Unit (Measure.dirac ()) 0 _).2.2
    ⟨zeroData Unit, 0, 0, 0, 0, fun _ _ => 0, zeroConditions _⟩

-- Outside the probability spaces: for the zero measure, any observations follow an approximate
-- factor model with no factor, since every almost-everywhere condition holds.
example {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → ℕ → Ω → ℝ) :
    HasApproximateFactorStructure (0 : Measure Ω) 0 X := by
  refine ⟨zeroData Ω, 0, 0, 0, 0, fun _ _ => 0, ?_⟩
  have h := zeroConditions (0 : Measure Ω)
  exact { h with
    model_equation := fun _ _ => by simp
    matrix_equation := fun _ _ _ _ => by simp }

end MathlibExtTest.Probability.ApproximateFactorModel
