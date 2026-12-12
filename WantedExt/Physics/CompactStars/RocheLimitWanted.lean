/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The Roche limit for a fluid satellite -/

open MeasureTheory Set Filter Topology

namespace WantedExt.Physics.CompactStars

@[expose] public section

/-- Open ellipsoid `{x : Σᵢ xᵢ²/aᵢ² < 1}`; `a₁` points to the primary, `a₂` along the orbit and
`a₃` along the rotation axis. -/
def starRocheEllipsoid (a : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∑ i, x i ^ 2 / a i ^ 2 < 1}

/-- Ellipsoid surface `{x : Σᵢ xᵢ²/aᵢ² = 1}`. -/
def starRocheSurface (a : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∑ i, x i ^ 2 / a i ^ 2 = 1}

/-- Index symbol `Aᵢ = a₁a₂a₃ ∫₀^∞ du / ((aᵢ² + u) √((a₁² + u)(a₂² + u)(a₃² + u)))`. -/
noncomputable def starRocheIndex (a : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  a 0 * a 1 * a 2 * ∫ u in Ioi (0 : ℝ),
    1 / ((a i ^ 2 + u) * Real.sqrt ((a 0 ^ 2 + u) * (a 1 ^ 2 + u) * (a 2 ^ 2 + u)))

/-- Total potential in the frame corotating with the orbit (Roche problem): self-gravity
`-Gρ ∫_E |x - y|⁻¹ dy`, quadratic tidal term `-(μ/2)(2x₁² - x₂² - x₃²)` and centrifugal term
`-(Ω²/2)(x₁² + x₂²)`. -/
noncomputable def starRochePotential (G ρ μ Ω : ℝ) (a : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(G * ρ) * (∫ y in starRocheEllipsoid a, 1 / ‖x - y‖) -
    μ / 2 * (2 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) - Ω ^ 2 / 2 * (x 0 ^ 2 + x 1 ^ 2)

/-- Roche equilibrium: a differentiable pressure `p` vanishing on the surface and positive
inside with `∇p = -ρ ∇Φ_total` inside the ellipsoid. -/
def starRocheEquilibrium (G ρ μ Ω : ℝ) (a : Fin 3 → ℝ) : Prop :=
  ∃ p : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn p (closure (starRocheEllipsoid a)) ∧
    (∀ x ∈ starRocheSurface a, p x = 0) ∧
    ∀ x ∈ starRocheEllipsoid a, 0 < p x ∧ DifferentiableAt ℝ p x ∧
      gradient p x = -ρ • gradient (starRochePotential G ρ μ Ω a) x

end

/-- **Roche limit.** Let `G, ρ > 0`, `μ = GM'/R³ > 0` and `Ω² = μ(1 + p)` with mass ratio `p > 0`.
1. The ellipsoid is an equilibrium exactly when
   `a₁²(2πGρA₁ - Ω² - 2μ) = a₂²(2πGρA₂ - Ω² + μ) = a₃²(2πGρA₃ + μ) > 0`.
2. For each `p > 0`, `μ/(πGρ)` is bounded on Roche equilibria by a value `μ̂(p) > 0` that is
   attained.
3. If the primary is a sphere of radius `R'` and density `ρ'`, equilibrium at orbital radius `R`
   requires `R ≥ (4ρ' / (3ρ μ̂(p)))^{1/3} R'`.
4. As `p → 0⁺` the coefficient `(4/(3μ̂(p)))^{1/3}` tends to a limit `≈ 2.455`.

Sources: S. Chandrasekhar, "The equilibrium and the stability of the Roche ellipsoids",
Astrophys. J. 138 (1963), 1182, <https://doi.org/10.1086/147716>; S. Chandrasekhar,
*Ellipsoidal Figures of Equilibrium* (Yale University Press, 1969), chapter "The Roche
ellipsoids"; É. Roche, Mém. Sect. Sci. Acad. Sci. Lett. Montpellier 1 (1849), 243–262. -/
public theorem_wanted roche_tidal_limit (G ρ : ℝ) (hG : 0 < G) (hρ : 0 < ρ) :
    (∀ (a : Fin 3 → ℝ) (μ Ω : ℝ), (∀ i, 0 < a i) → 0 < μ →
      (starRocheEquilibrium G ρ μ Ω a ↔
        a 0 ^ 2 * (2 * Real.pi * G * ρ * starRocheIndex a 0 - Ω ^ 2 - 2 * μ) =
          a 1 ^ 2 * (2 * Real.pi * G * ρ * starRocheIndex a 1 - Ω ^ 2 + μ) ∧
        a 1 ^ 2 * (2 * Real.pi * G * ρ * starRocheIndex a 1 - Ω ^ 2 + μ) =
          a 2 ^ 2 * (2 * Real.pi * G * ρ * starRocheIndex a 2 + μ) ∧
        0 < a 2 ^ 2 * (2 * Real.pi * G * ρ * starRocheIndex a 2 + μ))) ∧
    ∃ μhat : ℝ → ℝ,
      (∀ p : ℝ, 0 < p → 0 < μhat p ∧
        (∀ (a : Fin 3 → ℝ) (μ : ℝ), (∀ i, 0 < a i) → 0 < μ →
          starRocheEquilibrium G ρ μ (Real.sqrt (μ * (1 + p))) a →
          μ / (Real.pi * G * ρ) ≤ μhat p) ∧
        ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧
          starRocheEquilibrium G ρ (μhat p * (Real.pi * G * ρ))
            (Real.sqrt (μhat p * (Real.pi * G * ρ) * (1 + p))) a) ∧
      (∀ (p R R' ρ' : ℝ), 0 < p → 0 < R → 0 < R' → 0 < ρ' →
        let μ : ℝ := G * (4 / 3 * Real.pi * R' ^ 3 * ρ') / R ^ 3
        (∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧
          starRocheEquilibrium G ρ μ (Real.sqrt (μ * (1 + p))) a) →
        (4 * ρ' / (3 * ρ * μhat p)) ^ (1 / 3 : ℝ) * R' ≤ R) ∧
      ∃ L : ℝ, Tendsto (fun p => (4 / (3 * μhat p)) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 L) ∧
        |L - 2.455| < 0.001

end WantedExt.Physics.CompactStars
