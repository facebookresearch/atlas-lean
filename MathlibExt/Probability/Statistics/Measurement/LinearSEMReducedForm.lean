/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
public import MathlibExt.Probability.Statistics.Measurement.ReducedForm

/-!
# Reduced form and covariance of a linear structural equation model

States the reduced form and the covariance identity of a linear structural equation model with
the cross-covariance matrices of `AffineMMSE`, pairing `reducedForm_of_structural` and
`covariance_structural`.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.Measurement

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
open scoped Matrix

/-- **Reduced form and covariance of a linear structural equation model.** For the linear
structural equation model `y = B y + Γ x + ζ` with `1 - B` invertible, where the exogenous
vector `x` and the disturbance `ζ` are square-integrable with `Cov(x, ζ) = 0`, the reduced form
is `y = (1 - B)⁻¹ (Γ x + ζ)` and the covariance matrix of `y` is
`Cov(y) = (1 - B)⁻¹ (Γ Φ Γᵀ + Ψ) (1 - B)⁻ᵀ` with `Φ = Cov(x)` and `Ψ = Cov(ζ)`. Centering of
`x` and `ζ` is not needed, and no separate measurability assumptions are needed: square
integrability already makes each coordinate almost everywhere strongly measurable. The identity
is algebraic and carries no causal interpretation by itself. This pairs `reducedForm_of_structural`
and `covariance_structural`.

Source: K. Vehkalahti, *The matrices of SEM: a few words (and formulas)* (course
notes, Structural equation models), University of Helsinki, 2013, Section 'The
covariance matrix Σ', equation (5),
`https://wiki.helsinki.fi/xwiki/bin/download/SocStats/Structural%20equation%20models%2C%20fall%202014/WebHome/Matrices-of-SEM.pdf?rev=1.2` -/
public theorem linearSEM_reducedForm_covariance
    {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin m) ℝ)
    (y ζ : Ω → Fin n → ℝ) (x : Ω → Fin m → ℝ)
    (Φ : Matrix (Fin m) (Fin m) ℝ) (Ψ : Matrix (Fin n) (Fin n) ℝ)
    (hStruct : ∀ ω, y ω = B *ᵥ y ω + (Γ *ᵥ x ω + ζ ω))
    (hInvertible : IsUnit (1 - B))
    (hx2 : ∀ j, MemLp (fun ω ↦ x ω j) 2 μ)
    (hζ2 : ∀ i, MemLp (fun ω ↦ ζ ω i) 2 μ)
    (hUncorr : crossCovariance μ x ζ = 0)
    (hΦ : Φ = crossCovariance μ x x) (hΨ : Ψ = crossCovariance μ ζ ζ) :
    (∀ ω, y ω = (1 - B)⁻¹ *ᵥ (Γ *ᵥ x ω + ζ ω)) ∧
      crossCovariance μ y y = (1 - B)⁻¹ * (Γ * Φ * Γᵀ + Ψ) * ((1 - B)⁻¹)ᵀ := by
  have hdet : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det _).mp hInvertible
  have hs : ∀ ω, y ω = B *ᵥ y ω + Γ *ᵥ x ω + ζ ω := fun ω ↦
    (hStruct ω).trans (add_assoc _ _ _).symm
  refine ⟨reducedForm_of_structural B Γ y x ζ hdet hs, ?_⟩
  ext i j
  exact covariance_structural (P := μ) B Γ Φ Ψ y x ζ hdet hs hx2 hζ2
    (fun k l ↦ by rw [hΦ]; rfl) (fun k l ↦ by rw [hΨ]; rfl)
    (fun k l ↦ by simpa [crossCovariance] using congrFun (congrFun hUncorr k) l) i j

end MathlibExt.Probability.Statistics.Measurement
