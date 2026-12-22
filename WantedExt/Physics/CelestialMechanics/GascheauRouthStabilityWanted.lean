/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Gascheau–Routh linear stability of the triangular Lagrange points -/

open Polynomial

namespace WantedExt.Physics.CelestialMechanics

open WantedExt.Physics.AstrophysicalFluids

@[expose] public section

/-- The planar three-body vector field in a frame rotating with angular velocity `ω` (`G = 1`),
on states `(q, v)` of positions and velocities in `ℝ²`:
`q̇ᵢ = vᵢ`, `v̇ᵢ = -2ω J vᵢ + ω² qᵢ + ∑_{j ≠ i} mⱼ (qⱼ - qᵢ)/|qⱼ - qᵢ|³`, with
`J(a, b) = (-b, a)` the rotation by a right angle (Coriolis and centrifugal terms). -/
noncomputable def cmRotatingThreeBodyField (m : Fin 3 → ℝ) (ω : ℝ)
    (z : (Fin 3 → cmPlane) × (Fin 3 → cmPlane)) :
    (Fin 3 → cmPlane) × (Fin 3 → cmPlane) :=
  (z.2, fun i =>
    (-2 * ω) • (WithLp.toLp 2 ![-(z.2 i 1), z.2 i 0] : cmPlane) +
      ω ^ 2 • z.1 i +
      ∑ j : Fin 3, if j = i then 0 else (m j / ‖z.1 j - z.1 i‖ ^ 3) • (z.1 j - z.1 i))

/-- The planar circular restricted three-body vector field (primaries of masses `1 - μ` at
`(-μ, 0)` and `μ` at `(1 - μ, 0)`, unit angular velocity) on states `((x, y), (ẋ, ẏ))`:
`ẍ = 2ẏ + ∂ₓΩ`, `ÿ = -2ẋ + ∂ᵧΩ` with `Ω = (x² + y²)/2 + (1 - μ)/r₁ + μ/r₂`,
`r₁ = |(x + μ, y)|`, `r₂ = |(x - 1 + μ, y)|`. -/
noncomputable def cmRestrictedField (μ : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let x := z.1.1
  let y := z.1.2
  let r₁ := Real.sqrt ((x + μ) ^ 2 + y ^ 2)
  let r₂ := Real.sqrt ((x - 1 + μ) ^ 2 + y ^ 2)
  (z.2, (2 * z.2.2 + (x - (1 - μ) * (x + μ) / r₁ ^ 3 - μ * (x - 1 + μ) / r₂ ^ 3),
    -2 * z.2.1 + (y - (1 - μ) * y / r₁ ^ 3 - μ * y / r₂ ^ 3)))

end

/-- **Gascheau–Routh.** Let `m₁, m₂, m₃ > 0`, `m = m₁ + m₂ + m₃`, `G = 1`, and place the bodies
at the vertices of the unit equilateral triangle with centre of mass at the origin; this is an
equilibrium of `cmRotatingThreeBodyField` with `ω² = m`. Let `A` be the linearization (Fréchet
derivative) there and `β = (m₁m₂ + m₂m₃ + m₃m₁)/m²`. Then the characteristic polynomial of `A`
factors as `(λ⁴ + ω²λ² + (27/4)βω⁴) λ² (λ² + ω²)³`, the last factors coming from the symmetry
directions (rotation, scaling and centre of mass), and the transverse factor has distinct purely
imaginary roots (linear
stability) iff `27(m₁m₂ + m₂m₃ + m₃m₁) < m²`. In the restricted problem the characteristic
polynomial at `L₄ = (1/2 - μ, √3/2)` is `λ⁴ + λ² + (27/4)μ(1 - μ)`, and for `0 < μ ≤ 1/2` its
roots are distinct and purely imaginary iff `μ < μ_G = ½(1 - √(23/27)) ≈ 0.0385209`.

Sources: M. Gascheau, "Examen d'une classe d'équations différentielles et application à un cas
particulier du problème des trois corps", Comptes Rendus de l'Académie des Sciences 16 (1843),
393; E. J. Routh, "On Laplace's three particles, with a supplement on the stability of steady
motion", Proceedings of the London Mathematical Society 6 (1875), 86; K. R. Meyer, G. R. Hall
and D. Offin, *Introduction to Hamiltonian Dynamical Systems and the N-Body Problem*, 2nd ed.,
Springer (2009), ISBN 978-0-387-09724-4. -/
public theorem_wanted gascheau_routh_stability :
    let Stable : ℝ[X] → Prop := fun P =>
      (P.map (algebraMap ℝ ℂ)).roots.Nodup ∧ ∀ z ∈ (P.map (algebraMap ℝ ℂ)).roots, z.re = 0
    -- general masses
    (∀ m : Fin 3 → ℝ, (∀ i, 0 < m i) →
      let M : ℝ := m 0 + m 1 + m 2
      let ω : ℝ := Real.sqrt M
      let c : Fin 3 → cmPlane :=
        ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]]
      let com : cmPlane := M⁻¹ • ∑ i, m i • c i
      let zeq : (Fin 3 → cmPlane) × (Fin 3 → cmPlane) :=
        (fun i => c i - com, 0)
      let β : ℝ := (m 0 * m 1 + m 1 * m 2 + m 2 * m 0) / M ^ 2
      let quartic : ℝ[X] := X ^ 4 + C (ω ^ 2) * X ^ 2 + C (27 / 4 * β * ω ^ 4)
      cmRotatingThreeBodyField m ω zeq = 0 ∧
      LinearMap.charpoly (fderiv ℝ (cmRotatingThreeBodyField m ω) zeq).toLinearMap =
        quartic * (X ^ 2 * (X ^ 2 + C (ω ^ 2)) ^ 3) ∧
      (Stable quartic ↔ 27 * (m 0 * m 1 + m 1 * m 2 + m 2 * m 0) < M ^ 2)) ∧
    -- restricted problem
    (∀ μ : ℝ, 0 < μ → μ ≤ 1 / 2 →
      let L4 : (ℝ × ℝ) × (ℝ × ℝ) := ((1 / 2 - μ, Real.sqrt 3 / 2), (0, 0))
      let μG : ℝ := (1 / 2) * (1 - Real.sqrt (23 / 27))
      cmRestrictedField μ L4 = 0 ∧
      LinearMap.charpoly (fderiv ℝ (cmRestrictedField μ) L4).toLinearMap =
        X ^ 4 + X ^ 2 + C (27 / 4 * μ * (1 - μ)) ∧
      (Stable (X ^ 4 + X ^ 2 + C (27 / 4 * μ * (1 - μ))) ↔ μ < μG) ∧
      0.0385208 < μG ∧ μG < 0.0385210)

end WantedExt.Physics.CelestialMechanics
