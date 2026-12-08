/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.CrossProduct

open Set Matrix Real

namespace WantedExt.Physics

/-- **Electric-slab and magnetic-circle deflection of a Newtonian charge.**
A Newtonian point charge enters a uniform transverse electric slab at the origin with
velocity `v e₁`. Its charge is nonzero, its mass, entry speed and slab length are positive, and
the screen is a nonnegative distance `h` beyond the slab. The electric field `E` is signed. The
electric position `x` has velocity `u` on nonnegative times; `u` is right-continuous at entry
and continuous across the exit, has acceleration `(q E / m) e₂` before the exit time `τ`, and
zero acceleration afterwards. Acceleration is specified on open intervals, allowing jumps at
sharp field edges. The exit condition is `x τ 0 = ℓ`; the conclusions also establish the slab
traversal time.

In the slab, `x₂ = q E x₁² / (2 m v²)`, `x₃ = 0` and `u₁ = v`. The entry is the vertex
when `E ≠ 0`, with horizontal tangent; when `E = 0` the path is the axis. The signed exit angle
lies in `(-π/2, π/2)` and has tangent `q E ℓ / (m v²)`. The outgoing straight line's backward
extension passes through `(ℓ/2, 0, 0)`, and the screen displacement is
`δ = q E ℓ (ℓ/2 + h) / (m v²)`.

In a separate experiment, `y` has velocity `w` and obeys the magnetic Lorentz equation without
electric force, with the same charge, mass and initial velocity, and a constant field `b` of
magnitude `B > 0` perpendicular to that velocity. Its image is the circle in the plane normal
to `b` of radius `ρ = m v / (|q| B)`. If `E ≠ 0`, then `δ ≠ 0`, the two deflections determine
`v = |E| ℓ (ℓ/2 + h) / (|δ| B ρ)` and
`|q| / m = v / (B ρ) = |E| ℓ (ℓ/2 + h) / (|δ| (B ρ)²)`, and `q` has the sign of `δ / E`.

This is the sharp-edge, vacuum, single-speed Newtonian idealization. Historical measurements
and relativistic corrections are outside the statement. Coordinates use `Fin 3 → ℝ`, with
Euclidean lengths computed from the dot product rather than the function-space norm.

Source: H. Becquerel, “Déviation du rayonnement du radium dans un champ électrique”,
*Comptes rendus hebdomadaires des séances de l'Académie des sciences* 130 (1900), 809–815,
especially 811–812. Historical charge measurements: P. Curie and M. P. Curie, “Sur la charge
électrique des rayons déviables du radium”, ibid. 130 (1900), 647–650. -/
public theorem_wanted electric_magnetic_deflection {q m v ℓ h E B τ : ℝ}
    (hq : q ≠ 0) (hm : 0 < m) (hv : 0 < v) (hℓ : 0 < ℓ) (hh : 0 ≤ h)
    (hB : 0 < B) (hτ : 0 < τ) (x u y w : ℝ → Fin 3 → ℝ)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (u t) (Ici 0) t)
    (hu : ContinuousOn u (Ici 0)) (hx₀ : x 0 = 0) (hu₀ : u 0 = ![v, 0, 0])
    (hElectric : ∀ t ∈ Ioo 0 τ, HasDerivAt u ((q * E / m) • ![0, 1, 0]) t)
    (hFree : ∀ t ∈ Ioi τ, HasDerivAt u 0 t) (hExit : x τ 0 = ℓ)
    (b : Fin 3 → ℝ) (hb : √(b ⬝ᵥ b) = B) (hPerp : w 0 ⬝ᵥ b = 0)
    (hy : ∀ t, HasDerivAt y (w t) t) (hy₀ : y 0 = 0) (hw₀ : w 0 = ![v, 0, 0])
    (hLorentz : ∀ t, HasDerivAt w ((q / m) • (w t ⨯₃ b)) t) :
    let θ : ℝ := arctan (u τ 1 / u τ 0)
    let L : ℝ → Fin 3 → ℝ := fun t => x τ + (t - τ) • u τ
    let tScreen : ℝ := (ℓ + h) / v
    let δ : ℝ := x tScreen 1
    let ρ : ℝ := m * v / (|q| * B)
    τ = ℓ / v ∧
    (∀ t ∈ Icc 0 τ,
      x t 0 = v * t ∧ x t 0 ∈ Icc 0 ℓ ∧
      x t 1 = q * E / (2 * m * v ^ 2) * (x t 0) ^ 2 ∧ x t 2 = 0 ∧
      u t 0 = v) ∧
    (θ ∈ Ioo (-(π / 2)) (π / 2) ∧ tan θ = q * E * ℓ / (m * v ^ 2) ∧
      u τ = ![v, v * tan θ, 0] ∧
      (∀ t ∈ Ici τ, x t = L t) ∧ L (τ / 2) = ![ℓ / 2, 0, 0]) ∧
    (τ ≤ tScreen ∧ x tScreen 0 = ℓ + h ∧ x tScreen 2 = 0 ∧
      δ = q * E * ℓ / (m * v ^ 2) * (ℓ / 2 + h)) ∧
    (0 < ρ ∧ ∃ c : Fin 3 → ℝ,
      range y = {p : Fin 3 → ℝ | (p - c) ⬝ᵥ b = 0 ∧
        √((p - c) ⬝ᵥ (p - c)) = ρ}) ∧
    (E ≠ 0 → δ ≠ 0 ∧
      v = |E| * ℓ * (ℓ / 2 + h) / (|δ| * B * ρ) ∧
      |q| / m = v / (B * ρ) ∧
      |q| / m = |E| * ℓ * (ℓ / 2 + h) / (|δ| * (B * ρ) ^ 2) ∧
      SignType.sign q = SignType.sign (δ / E))

end WantedExt.Physics
