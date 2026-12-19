/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Maclaurin, Jacobi and Dedekind ellipsoids -/

open MeasureTheory Set

namespace WantedExt.Physics.CompactStars

@[expose] public section

/-- Open ellipsoid `{x : Σᵢ xᵢ²/aᵢ² < 1}` with semi-axes `a`. -/
def starEllipsoid (a : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∑ i, x i ^ 2 / a i ^ 2 < 1}

/-- Ellipsoid surface `{x : Σᵢ xᵢ²/aᵢ² = 1}`. -/
def starEllipsoidSurface (a : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∑ i, x i ^ 2 / a i ^ 2 = 1}

/-- Newtonian potential of the homogeneous ellipsoid, `Φ(x) = -Gρ ∫_E |x - y|⁻¹ dy`. -/
noncomputable def starEllipsoidPotential (G ρ : ℝ) (a : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(G * ρ) * ∫ y in starEllipsoid a, 1 / ‖x - y‖

/-- `Δ(u) = √((a₁² + u)(a₂² + u)(a₃² + u))`. -/
noncomputable def starEllipsoidDelta (a : Fin 3 → ℝ) (u : ℝ) : ℝ :=
  Real.sqrt ((a 0 ^ 2 + u) * (a 1 ^ 2 + u) * (a 2 ^ 2 + u))

/-- Index symbol `Aᵢ = a₁a₂a₃ ∫₀^∞ du / ((aᵢ² + u) Δ(u))`. -/
noncomputable def starIndexA (a : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  a 0 * a 1 * a 2 * ∫ u in Ioi (0 : ℝ), 1 / ((a i ^ 2 + u) * starEllipsoidDelta a u)

/-- Index symbol `Aᵢⱼ = a₁a₂a₃ ∫₀^∞ du / ((aᵢ² + u)(aⱼ² + u) Δ(u))`. -/
noncomputable def starIndexAA (a : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  a 0 * a 1 * a 2 *
    ∫ u in Ioi (0 : ℝ), 1 / ((a i ^ 2 + u) * (a j ^ 2 + u) * starEllipsoidDelta a u)

/-- Index symbol `Bᵢⱼ = a₁a₂a₃ ∫₀^∞ u du / ((aᵢ² + u)(aⱼ² + u) Δ(u))`. -/
noncomputable def starIndexB (a : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  a 0 * a 1 * a 2 *
    ∫ u in Ioi (0 : ℝ), u / ((a i ^ 2 + u) * (a j ^ 2 + u) * starEllipsoidDelta a u)

/-- Projection `(x₁, x₂, 0)` of `x` onto the equatorial plane. -/
noncomputable def starEquatorialPart (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x - x 2 • EuclideanSpace.single 2 1

/-- Rigidly rotating equilibrium of the homogeneous incompressible ellipsoid (angular velocity
`Ω` about `x₃`): there is a differentiable pressure `p` with `p = 0` on the surface, `p > 0`
inside, and the rotating-frame Euler equation `∇p = ρ(-∇Φ + Ω²(x₁, x₂, 0))` inside. -/
def starRigidEquilibrium (G ρ Ω : ℝ) (a : Fin 3 → ℝ) : Prop :=
  ∃ p : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn p (closure (starEllipsoid a)) ∧
    (∀ x ∈ starEllipsoidSurface a, p x = 0) ∧
    ∀ x ∈ starEllipsoid a, 0 < p x ∧ DifferentiableAt ℝ p x ∧
      gradient p x = ρ • (-gradient (starEllipsoidPotential G ρ a) x +
        Ω ^ 2 • starEquatorialPart x)

/-- Dedekind velocity field `u = Λ(-(a₁/a₂) x₂, (a₂/a₁) x₁, 0)` of uniform vorticity. -/
noncomputable def starDedekindVelocity (Λ : ℝ) (a : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (-Λ * (a 0 / a 1) * x 1) • EuclideanSpace.single 0 1 +
    (Λ * (a 1 / a 0) * x 0) • EuclideanSpace.single 1 1

/-- Steady Euler–Poisson flow with the figure at rest: a pressure `p` continuous up to the
surface, vanishing on the surface and positive inside with `(u·∇)u = -∇p/ρ - ∇Φ` inside,
`∇·u = 0`, and `u` tangent to the surface (`Σᵢ uᵢ xᵢ / aᵢ² = 0`). -/
def starDedekindSteady (G ρ Λ : ℝ) (a : Fin 3 → ℝ) : Prop :=
  (∃ p : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn p (closure (starEllipsoid a)) ∧
    (∀ x ∈ starEllipsoidSurface a, p x = 0) ∧
    ∀ x ∈ starEllipsoid a, 0 < p x ∧ DifferentiableAt ℝ p x ∧
      fderiv ℝ (starDedekindVelocity Λ a) x (starDedekindVelocity Λ a x) =
        -(1 / ρ) • gradient p x - gradient (starEllipsoidPotential G ρ a) x) ∧
  (∀ x, ∑ i, fderiv ℝ (fun y => starDedekindVelocity Λ a y i) x (EuclideanSpace.single i 1) = 0) ∧
  ∀ x ∈ starEllipsoidSurface a, ∑ i, starDedekindVelocity Λ a x i * x i / a i ^ 2 = 0

/-- Maclaurin relation
`Ω²/(πGρ) = 2√(1-e²)(3 - 2e²) arcsin e / e³ - 6(1 - e²)/e²`. -/
noncomputable def starMaclaurinFrequency (e : ℝ) : ℝ :=
  2 * Real.sqrt (1 - e ^ 2) / e ^ 3 * (3 - 2 * e ^ 2) * Real.arcsin e - 6 * (1 - e ^ 2) / e ^ 2

/-- Semi-axes `(1, 1, √(1 - e²))` of the oblate spheroid of eccentricity `e`, scaled by `s`. -/
noncomputable def starSpheroidAxes (s e : ℝ) : Fin 3 → ℝ :=
  ![s, s, s * Real.sqrt (1 - e ^ 2)]

end

/-- **Maclaurin–Jacobi–Dedekind theorem.** Let `G, ρ > 0`.
1. Inside every ellipsoid `Φ = -πGρ(I - Σᵢ Aᵢxᵢ²)` with `I = Σᵢ Aᵢaᵢ²`.
2. (Maclaurin) For `e ∈ (0, 1)` the spheroid of eccentricity `e` is a rigidly rotating
   equilibrium exactly when `Ω² = πGρ · M(e)` with `M` the Maclaurin relation; `M` attains its
   maximum `≈ 0.4493` on `(0, 1)` at `e ≈ 0.9300`.
3. (Jacobi) A triaxial ellipsoid `a₁ > a₂ > a₃` is a rigidly rotating equilibrium exactly when
   `a₁²a₂²A₁₂ = a₃²A₃` and `Ω² = 2πGρB₁₂`; this sequence bifurcates from the Maclaurin sequence at
   the unique `e* ≈ 0.8127` where the spheroid satisfies the Jacobi condition, with
   `M(e*) ≈ 0.3742`, and Jacobi ellipsoids accumulate at that spheroid.
4. (Dedekind) For every Jacobi ellipsoid with angular velocity `Ω` and every `Λ` with
   `Λ² = Ω²`, the congruent ellipsoid at rest with internal velocity `Λ(-(a₁/a₂)x₂, (a₂/a₁)x₁, 0)`
   is a steady Euler–Poisson flow.

Source: S. Chandrasekhar, *Ellipsoidal Figures of Equilibrium* (Yale University Press, 1969),
chapters "The Maclaurin spheroids", "The Jacobi ellipsoids" and "The Riemann ellipsoids". -/
public theorem_wanted maclaurin_jacobi_dedekind (G ρ : ℝ) (hG : 0 < G) (hρ : 0 < ρ) :
    (∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) → ∀ x ∈ starEllipsoid a,
      starEllipsoidPotential G ρ a x = -(Real.pi * G * ρ) *
        ((∑ i, starIndexA a i * a i ^ 2) - ∑ i, starIndexA a i * x i ^ 2)) ∧
    (∀ (s e Ω : ℝ), 0 < s → e ∈ Ioo (0 : ℝ) 1 →
      (starRigidEquilibrium G ρ Ω (starSpheroidAxes s e) ↔
        Ω ^ 2 = Real.pi * G * ρ * starMaclaurinFrequency e)) ∧
    (∃ emax ∈ Ioo (0 : ℝ) 1,
      (∀ e ∈ Ioo (0 : ℝ) 1, starMaclaurinFrequency e ≤ starMaclaurinFrequency emax) ∧
      |emax - 0.9300| < 0.0005 ∧ |starMaclaurinFrequency emax - 0.4493| < 0.00005) ∧
    (∀ (a : Fin 3 → ℝ) (Ω : ℝ), a 0 > a 1 → a 1 > a 2 → a 2 > 0 →
      (starRigidEquilibrium G ρ Ω a ↔
        a 0 ^ 2 * a 1 ^ 2 * starIndexAA a 0 1 = a 2 ^ 2 * starIndexA a 2 ∧
        Ω ^ 2 = 2 * Real.pi * G * ρ * starIndexB a 0 1)) ∧
    (∃ estar ∈ Ioo (0 : ℝ) 1,
      (∀ e ∈ Ioo (0 : ℝ) 1, (starSpheroidAxes 1 e 0 ^ 2 * starSpheroidAxes 1 e 1 ^ 2 *
          starIndexAA (starSpheroidAxes 1 e) 0 1 =
          starSpheroidAxes 1 e 2 ^ 2 * starIndexA (starSpheroidAxes 1 e) 2 ↔ e = estar)) ∧
      |estar - 0.8127| < 0.00005 ∧ |starMaclaurinFrequency estar - 0.3742| < 0.00005 ∧
      ∀ ε : ℝ, 0 < ε → ∃ (b₂ b₃ Ω : ℝ), 1 > b₂ ∧ b₂ > b₃ ∧ b₃ > 0 ∧ 1 - b₂ < ε ∧
        |b₃ - Real.sqrt (1 - estar ^ 2)| < ε ∧ starRigidEquilibrium G ρ Ω ![1, b₂, b₃]) ∧
    ∀ (a : Fin 3 → ℝ) (Ω Λ : ℝ), a 0 > a 1 → a 1 > a 2 → a 2 > 0 →
      starRigidEquilibrium G ρ Ω a → Λ ^ 2 = Ω ^ 2 → starDedekindSteady G ρ Λ a

end WantedExt.Physics.CompactStars
