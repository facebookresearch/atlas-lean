/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Lichtenstein's equatorial symmetry theorem -/

open MeasureTheory

namespace WantedExt.Physics.CompactStars

@[expose] public section

/-- Newtonian potential (positive convention) of a homogeneous body `D` of density `ρ`,
`U(x) = Gρ ∫_D |x - y|⁻¹ dy`. -/
noncomputable def starLichtensteinPotential (G ρ : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  G * ρ * ∫ y in D, 1 / ‖x - y‖

/-- Reflection in the plane `x₃ = z₀`: `(x₁, x₂, x₃) ↦ (x₁, x₂, 2z₀ - x₃)`. -/
noncomputable def starReflectZ (z₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  x + (2 * (z₀ - x 2)) • EuclideanSpace.single 2 1

/-- `D` is a bounded connected open set with `C¹` boundary: `D = {ψ < 0}` and `∂D = {ψ = 0}` for
a `C¹` function `ψ` with `∇ψ ≠ 0` on `∂D`. -/
def starC1Domain (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Bornology.IsBounded D ∧ IsOpen D ∧ IsConnected D ∧
  ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 ψ ∧ D = {x | ψ x < 0} ∧
    frontier D = {x | ψ x = 0} ∧ ∀ x ∈ frontier D, gradient ψ x ≠ 0

/-- Equilibrium of the uniformly rotating homogeneous fluid `D`: the effective potential
`U + ½Ω²(x₁² + x₂²)` equals a constant `c` on `∂D` and exceeds `c` in `D` (so the pressure
`p = ρ (U + ½Ω²(x₁² + x₂²) - c)` is positive inside and vanishes on the boundary). -/
def starRotatingEquilibrium (G ρ Ω : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ c : ℝ,
    (∀ x ∈ frontier D, starLichtensteinPotential G ρ D x + Ω ^ 2 / 2 * (x 0 ^ 2 + x 1 ^ 2) = c) ∧
    ∀ x ∈ D, c < starLichtensteinPotential G ρ D x + Ω ^ 2 / 2 * (x 0 ^ 2 + x 1 ^ 2)

end

/-- **Lichtenstein's theorem.** Every equilibrium figure `D` (bounded, connected, open, with `C¹`
boundary) of a homogeneous incompressible self-gravitating fluid of density `ρ > 0` rotating
rigidly about the `x₃`-axis is symmetric about a plane perpendicular to the axis: there is `z₀`
with `x ∈ D ↔ (x₁, x₂, 2z₀ - x₃) ∈ D`.

Sources: L. Lichtenstein, *Gleichgewichtsfiguren rotierender Flüssigkeiten* (Springer, Berlin,
1933); J.-L. Tassoul, *Theory of Rotating Stars* (Princeton University Press, 1978), chapter on
general mechanical properties of stars in permanent rotation. -/
public theorem_wanted lichtenstein_equatorial_symmetry (G ρ Ω : ℝ) (hG : 0 < G) (hρ : 0 < ρ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (hD : starC1Domain D)
    (heq : starRotatingEquilibrium G ρ Ω D) :
    ∃ z₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ D ↔ starReflectZ z₀ x ∈ D

end WantedExt.Physics.CompactStars
