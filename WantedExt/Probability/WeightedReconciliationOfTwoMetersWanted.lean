/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquares
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Probability.Moments.Variance

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares

namespace WantedExt.Probability.WeightedReconciliationOfTwoMeters

/-- **Weighted reconciliation of two meters.** On a probability space, readings `θ + e₁`
and `θ + e₂` with square-integrable errors of positive variances `v₁` and `v₂` have the GLS
estimate `(v₂ * y₁ + v₁ * y₂) / (v₁ + v₂)` for the intercept design and diagonal working
covariance. It uniquely minimizes the inverse-variance weighted squared residuals. Centered
errors make it unbiased for every parameter value. With zero cross covariance, its variance
is the scalar inverse-information entry `v₁ * v₂ / (v₁ + v₂)`, at most either meter variance,
and minimal among all fixed linear combinations unbiased for every parameter value.

If the first error has nonzero mean `β` and the second has mean zero, the bias is
`v₂ * β / (v₁ + v₂)`. For variances `1` and `4` and `e₂ = 2 * e₁`, the variance is `36 / 25`,
not `4 / 5`. Centering and zero covariance are conditional hypotheses so these refinements
apply to the same model. Square-integrability supplies the required finite moments.

Source: A. C. Aitken, *On least squares and linear combination of observations*,
Proc. Roy. Soc. Edinburgh 55 (1936), 42–48; ATLAS, *Weighted reconciliation of two meters*. -/
public theorem_wanted weightedReconciliationOfTwoMeters {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (θ : ℝ) (e₁ e₂ : Ω → ℝ)
    (he₁ : MemLp e₁ 2 μ) (he₂ : MemLp e₂ 2 μ) (v₁ v₂ : ℝ)
    (h₁ : 0 < v₁) (h₂ : 0 < v₂)
    (hv₁ : variance e₁ μ = v₁) (hv₂ : variance e₂ μ = v₂) :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![v₁, v₂]
    let estimate := fun y₁ y₂ : ℝ => (v₂ * y₁ + v₁ * y₂) / (v₁ + v₂)
    let loss := fun y₁ y₂ x : ℝ => (y₁ - x) ^ 2 / v₁ + (y₂ - x) ^ 2 / v₂
    let E := fun (t : ℝ) ω => estimate (t + e₁ ω) (t + e₂ ω)
    (∀ y₁ y₂ : ℝ, (glsMatrix X V *ᵥ ![y₁, y₂]) 0 = estimate y₁ y₂) ∧
    (∀ y₁ y₂ x : ℝ,
      loss y₁ y₂ (estimate y₁ y₂) ≤ loss y₁ y₂ x ∧
      (loss y₁ y₂ x = loss y₁ y₂ (estimate y₁ y₂) ↔ x = estimate y₁ y₂)) ∧
    ((∫ ω, e₁ ω ∂μ) = 0 → (∫ ω, e₂ ω ∂μ) = 0 →
      ∀ t : ℝ, (∫ ω, E t ω ∂μ) = t) ∧
    (covariance e₁ e₂ μ = 0 →
      variance (E θ) μ = ((Xᵀ * V⁻¹ * X)⁻¹) 0 0 ∧
      variance (E θ) μ = v₁ * v₂ / (v₁ + v₂) ∧
      variance (E θ) μ ≤ min v₁ v₂) ∧
    ((∫ ω, e₁ ω ∂μ) = 0 → (∫ ω, e₂ ω ∂μ) = 0 →
      covariance e₁ e₂ μ = 0 →
      ∀ a b : ℝ,
        (∀ t : ℝ, (∫ ω, a * (t + e₁ ω) + b * (t + e₂ ω) ∂μ) = t) →
        variance (E θ) μ ≤ variance (fun ω => a * (θ + e₁ ω) + b * (θ + e₂ ω)) μ) ∧
    (∀ β : ℝ, β ≠ 0 → (∫ ω, e₁ ω ∂μ) = β → (∫ ω, e₂ ω ∂μ) = 0 →
      (∫ ω, E θ ω ∂μ) - θ = v₂ * β / (v₁ + v₂)) ∧
    (v₁ = 1 → v₂ = 4 → e₂ = (fun ω => 2 * e₁ ω) →
      variance (E θ) μ = 36 / 25 ∧ variance (E θ) μ ≠ 4 / 5)

end WantedExt.Probability.WeightedReconciliationOfTwoMeters
