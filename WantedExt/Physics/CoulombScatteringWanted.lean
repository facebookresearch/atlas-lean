/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PhyslibExt.Mechanics.OrbitalPorts

/-! # Coulomb scattering: deflection and closest approach -/

open Filter Matrix Set
open scoped Topology

namespace WantedExt.Physics

/-- Collision-free Coulomb motion with incoming speed `u` along the unit vector `e`.
The incoming asymptotic line is `d + ℝ e`, with `d` perpendicular to `e` and length `p`.
Only the transverse position converges: Coulomb motion can have a logarithmic longitudinal
correction to uniform motion. All lengths are the Euclidean lengths of `OrbitalPorts`. -/
public def IsCoulombIncoming (m κ u p : ℝ) (x v : ℝ → Fin 3 → ℝ)
    (e d : Fin 3 → ℝ) : Prop :=
  (∀ t, 0 < OrbitalPorts.radius (x t)) ∧
  (∀ t, HasDerivAt x (v t) t) ∧
  (∀ t, HasDerivAt v ((κ / (m * OrbitalPorts.radius (x t) ^ 3)) • x t) t) ∧
  OrbitalPorts.speedSq e = 1 ∧ d ⬝ᵥ e = 0 ∧ OrbitalPorts.radius d = p ∧
  Tendsto v atBot (𝓝 (u • e)) ∧
  Tendsto (fun t => x t ⬝ᵥ e) atBot atBot ∧
  Tendsto (fun t => x t - (x t ⬝ᵥ e) • e) atBot (𝓝 d)

/-- Two particles obey Newton's equations with equal and opposite Coulomb forces.
The incoming speed and asymptotic line are those of their relative position and velocity.
Derivatives of `m • v₁` and `M • v₂` express the two momentum balances. -/
public def IsTwoBodyCoulombIncoming (m M κ u p : ℝ)
    (x₁ v₁ x₂ v₂ : ℝ → Fin 3 → ℝ) (e d : Fin 3 → ℝ) : Prop :=
  let r := fun t => x₁ t - x₂ t
  (∀ t, 0 < OrbitalPorts.radius (r t)) ∧
  (∀ t, HasDerivAt x₁ (v₁ t) t) ∧
  (∀ t, HasDerivAt x₂ (v₂ t) t) ∧
  (∀ t, HasDerivAt (fun s => m • v₁ s)
    ((κ / OrbitalPorts.radius (r t) ^ 3) • r t) t) ∧
  (∀ t, HasDerivAt (fun s => M • v₂ s)
    ((-κ / OrbitalPorts.radius (r t) ^ 3) • r t) t) ∧
  OrbitalPorts.speedSq e = 1 ∧ d ⬝ᵥ e = 0 ∧ OrbitalPorts.radius d = p ∧
  Tendsto (fun t => v₁ t - v₂ t) atBot (𝓝 (u • e)) ∧
  Tendsto (fun t => r t ⬝ᵥ e) atBot atBot ∧
  Tendsto (fun t => r t - (r t ⬝ᵥ e) • e) atBot (𝓝 d)

/-- The outgoing direction, occupied hyperbolic branch, and attained closest approach
for Coulomb scattering, with signed coupling `κ` and unsigned deflection. -/
public def CoulombScatteringOrbit (m κ u p : ℝ) (x v : ℝ → Fin 3 → ℝ)
    (e d e' : Fin 3 → ℝ) : Prop :=
  let b := 2 * |κ| / (m * u ^ 2)
  let φ := 2 * Real.arctan (b / (2 * p))
  let a := b / 2
  let c := Real.sqrt (a ^ 2 + p ^ 2)
  let σ : ℝ := if 0 < κ then 1 else -1
  let rmin := c + σ * a
  ∃ (n w : Fin 3 → ℝ) (tmin : ℝ),
    OrbitalPorts.speedSq e' = 1 ∧ Tendsto v atTop (𝓝 (u • e')) ∧
    (∃! θ : ℝ, θ ∈ Ioo 0 Real.pi ∧ e' ⬝ᵥ e = Real.cos θ ∧
      Real.cot (θ / 2) = 2 * p / b) ∧
    e' ⬝ᵥ e = Real.cos φ ∧ Real.cot (φ / 2) = 2 * p / b ∧
    e' = Real.cos φ • e + (σ * Real.sin φ / p) • d ∧
    0 < σ * ((e' - e) ⬝ᵥ d) ∧
    OrbitalPorts.speedSq n = 1 ∧ OrbitalPorts.speedSq w = 1 ∧ n ⬝ᵥ w = 0 ∧
    range x = range (fun s : ℝ =>
      (c + σ * a * Real.cosh s) • n + (p * Real.sinh s) • w) ∧
    (∀ t, OrbitalPorts.radius (x t) -
      OrbitalPorts.radius (x t - (2 * c) • n) = σ * b) ∧
    (∀ t, OrbitalPorts.eccentricityVector (-κ / m) (x t) (v t) =
      (-(σ * c / a)) • n) ∧
    0 < rmin ∧ x tmin = rmin • n ∧ v tmin ⬝ᵥ n = 0 ∧
    OrbitalPorts.radius (x tmin) = rmin ∧
    (∀ t, rmin ≤ OrbitalPorts.radius (x t)) ∧
    Real.sqrt (OrbitalPorts.speedSq (v tmin)) = u * p / rmin ∧
    Real.sqrt (OrbitalPorts.speedSq (v tmin)) =
      u * Real.sqrt (1 - σ * b / rmin) ∧
    (0 < κ → rmin = b / 2 + Real.sqrt (b ^ 2 / 4 + p ^ 2) ∧
      rmin = (b / 2) * (1 + 1 / Real.sin (φ / 2)))

/-- The scattering law over all positive impact parameters, its endpoint limits,
and the head-on stopping distance for a repulsive fixed centre. -/
public def CoulombScatteringLaw (m u κ : ℝ) : Prop :=
  let b := 2 * |κ| / (m * u ^ 2)
  let Φ : ℝ → ℝ := fun p => 2 * Real.arctan (b / (2 * p))
  StrictAntiOn Φ (Ioi 0) ∧ BijOn Φ (Ioi 0) (Ioo 0 Real.pi) ∧
  Tendsto Φ (𝓝[>] 0) (𝓝 Real.pi) ∧ Tendsto Φ atTop (𝓝 0) ∧
  (∀ (p : ℝ), 0 < p → ∀ (x v : ℝ → Fin 3 → ℝ) (e d : Fin 3 → ℝ),
    IsCoulombIncoming m κ u p x v e d →
    ∃ e' : Fin 3 → ℝ, CoulombScatteringOrbit m κ u p x v e d e') ∧
  (0 < κ → ∀ (x v : ℝ → Fin 3 → ℝ) (e d : Fin 3 → ℝ),
    IsCoulombIncoming m κ u 0 x v e d →
    ∃ tmin : ℝ, OrbitalPorts.radius (x tmin) = b ∧ v tmin = 0 ∧
      ∀ t, b ≤ OrbitalPorts.radius (x t))

/-- Coulomb scattering by a fixed centre and by a target of finite mass.
For `m > 0`, `u > 0`, `κ ≠ 0` and impact parameter `p > 0`, set
`b = 2 |κ| / (m u²)` and `Φ p = 2 arctan (b / (2 p))`.
A collision-free global trajectory incoming along a line at distance `p` has outgoing
velocity `u e'` and a unique unsigned deflection `φ ∈ (0, π)`, with
`e' · e = cos φ`, `φ = Φ p` and `cot (φ/2) = 2p/b`. The map `Φ` is a strictly decreasing
bijection from `(0, ∞)` onto `(0, π)`, tending to `π` at zero from the right and to zero
at infinity.

With `a = b/2`, `c = √(a² + p²)` and `σ = 1` for repulsion or `-1` for attraction,
the whole orbit is the branch `(c + σ a cosh s) n + p sinh s w` for orthonormal axes `n, w`.
The foci are `0` and `2c n`, with signed difference of distances `σ b`: the origin is the
outer focus for repulsion and the inner focus for attraction. The existing eccentricity vector
with gravitational parameter `-κ/m` is the constant `-(σ c/a) n`. The outgoing transverse
component has sign `σ`, so repulsion turns away from the centre and attraction toward it.
The least radius `rmin = c + σ a` is attained, with speed
`u p / rmin = u √(1 - σ b/rmin)`. For repulsion,
`rmin = b/2 + √(b²/4 + p²) = (b/2)(1 + 1/sin (φ/2))`;
a head-on trajectory stops at radius `b`. For attraction `b` is only a length scale.

For two particles of positive masses `m, M`, the separate Newton momentum equations imply
that their separation and relative velocity satisfy the fixed-centre equation with reduced mass
`μ = m M / (m + M)`. All the scattering relations hold with `m` replaced by `μ` and `u` the
incoming relative speed. Their centre of mass moves uniformly with velocity `V`, and particle 1
has centre-of-mass velocity `v₁ - V = (M / (m + M)) (v₁ - v₂)`. Its incoming and outgoing
velocities are therefore `(M / (m + M)) u e` and `(M / (m + M)) u e'`. The dot product of these
limits identifies the same unique `φ = Φ p` as particle 1's centre-of-mass deflection.

Source: E. Rutherford, "The scattering of α and β particles by matter and the structure
of the atom", Philosophical Magazine, Series 6, 21 (1911), 669–688, Section 2,
pp. 671–673, Eq. (1) and its footnote on attractive forces,
https://doi.org/10.1080/14786440508637080. -/
public theorem_wanted coulomb_scattering (m u κ : ℝ)
    (hm : 0 < m) (hu : 0 < u) (hκ : κ ≠ 0) :
    CoulombScatteringLaw m u κ ∧
    ∀ (M : ℝ), 0 < M →
      let μ := m * M / (m + M)
      let α := M / (m + M)
      let b := 2 * |κ| / (μ * u ^ 2)
      let Φ : ℝ → ℝ := fun p => 2 * Real.arctan (b / (2 * p))
      0 < μ ∧ 0 < α ∧ CoulombScatteringLaw μ u κ ∧
      ∀ (p : ℝ), 0 ≤ p → ∀ (x₁ v₁ x₂ v₂ : ℝ → Fin 3 → ℝ) (e d : Fin 3 → ℝ),
        IsTwoBodyCoulombIncoming m M κ u p x₁ v₁ x₂ v₂ e d →
        let r := fun t => x₁ t - x₂ t
        let v := fun t => v₁ t - v₂ t
        let X := fun t => (1 / (m + M)) • (m • x₁ t + M • x₂ t)
        IsCoulombIncoming μ κ u p r v e d ∧
        ∃ V : Fin 3 → ℝ,
          (∀ t, (1 / (m + M)) • (m • v₁ t + M • v₂ t) = V) ∧
          (∀ t, X t = X 0 + t • V) ∧
          (∀ t, x₁ t - X t = α • r t ∧ v₁ t - V = α • v t) ∧
          Tendsto (fun t => v₁ t - V) atBot (𝓝 ((α * u) • e)) ∧
          (0 < p → ∃ e' : Fin 3 → ℝ,
            CoulombScatteringOrbit μ κ u p r v e d e' ∧
            Tendsto (fun t => v₁ t - V) atTop (𝓝 ((α * u) • e')) ∧
            (∃! φ : ℝ, φ ∈ Ioo 0 Real.pi ∧
              ((α * u) • e') ⬝ᵥ ((α * u) • e) = (α * u) ^ 2 * Real.cos φ ∧
              φ = Φ p ∧ Real.cot (φ / 2) = 2 * p / b))

end WantedExt.Physics
