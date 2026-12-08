/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Circular Couette flow between rotating cylinders -/

open Set
open scoped ContDiff

namespace WantedExt.Physics

/-- For `0 < a < b`, real cylinder angular velocities `ωa`, `ωb`, viscosity `η > 0`, and density
`ρ > 0`, the angular velocity `omega r = -A / (2 * r ^ 2) + B`, with
`A = 2 * a ^ 2 * b ^ 2 / (b ^ 2 - a ^ 2) * (ωb - ωa)` and
`B = (b ^ 2 * ωb - a ^ 2 * ωa) / (b ^ 2 - a ^ 2)`, is smooth on `[a, b]` and satisfies no slip.
On the open annulus in Euclidean three-space, its velocity is `omega r • (-y, x, 0)`. For every
radial pressure with derivative `ρ * r * omega r ^ 2`, velocity and pressure are smooth and solve
`ρ • (v · ∇)v = -∇p + η • Δv` and `∇ · v = 0`, with no body force.

The profile is unique on `[a, b]` among `C²` rotational profiles with the same boundary values
solving these steady equations with a differentiable pressure field. The convective derivative
is `fderiv ℝ v x (v x)`; divergence is the sum of the three diagonal coordinate derivatives.
Smoothness and the equations are asserted only on the annulus, excluding the singular axis.

For any axial length `l`, the torque exerted by the outer fluid on the inner fluid is
`2 * π * η * l * r ^ 3 * omega' r =
4 * π * η * l * a ^ 2 * b ^ 2 / (b ^ 2 - a ^ 2) * (ωb - ωa)` at every `r ∈ [a, b]`.
Endpoint derivatives are taken within `[a, b]`. Equal cylinder angular velocities give rigid
rotation and zero transmitted torque. The discussion of Taylor vortex bands is physical context;
no quantitative stability threshold is asserted.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books (2010), Sections 41-1 and 41-6, Eqs. (41.1)–(41.11),
https://www.feynmanlectures.caltech.edu/II_41.html. -/
public theorem_wanted circular_couette_flow {a b ωa ωb η ρ : ℝ}
    (ha : 0 < a) (hab : a < b) (hη : 0 < η) (hρ : 0 < ρ) :
    let A : ℝ := 2 * a ^ 2 * b ^ 2 / (b ^ 2 - a ^ 2) * (ωb - ωa)
    let B : ℝ := (b ^ 2 * ωb - a ^ 2 * ωa) / (b ^ 2 - a ^ 2)
    let omega : ℝ → ℝ := fun r => -A / (2 * r ^ 2) + B
    let radius : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    let D : Set (EuclideanSpace ℝ (Fin 3)) := {x | a < radius x ∧ radius x < b}
    let velocity : (ℝ → ℝ) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun Ω x =>
      Ω (radius x) • (WithLp.toLp 2 ![-x 1, x 0, 0])
    let Steady : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3) → ℝ) → Prop := fun v P =>
      ContDiffOn ℝ 2 v D ∧ DifferentiableOn ℝ P D ∧
        ∀ x ∈ D,
          ρ • fderiv ℝ v x (v x) = -gradient P x + η • Laplacian.laplacian v x ∧
            (∑ i : Fin 3, (fderiv ℝ v x (EuclideanSpace.single i 1)) i) = 0
    let torque : ℝ → ℝ → ℝ := fun l r =>
      2 * Real.pi * η * l * r ^ 3 * derivWithin omega (Icc a b) r
    ContDiffOn ℝ ∞ omega (Icc a b) ∧
    omega a = ωa ∧ omega b = ωb ∧
    (∀ p : ℝ → ℝ, (∀ r ∈ Ioo a b, HasDerivAt p (ρ * r * omega r ^ 2) r) →
      ContDiffOn ℝ ∞ (velocity omega) D ∧ ContDiffOn ℝ ∞ (p ∘ radius) D ∧
        Steady (velocity omega) (p ∘ radius)) ∧
    (∀ (Ω : ℝ → ℝ) (P : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiffOn ℝ 2 Ω (Icc a b) → Ω a = ωa → Ω b = ωb →
        Steady (velocity Ω) P → EqOn Ω omega (Icc a b)) ∧
    (∀ (l : ℝ) (r : ℝ), r ∈ Icc a b →
      torque l r = 4 * Real.pi * η * l * a ^ 2 * b ^ 2 / (b ^ 2 - a ^ 2) * (ωb - ωa)) ∧
    (ωa = ωb → EqOn omega (fun _ => ωa) (Icc a b) ∧
      ∀ (l : ℝ) (r : ℝ), r ∈ Icc a b → torque l r = 0)

end WantedExt.Physics
