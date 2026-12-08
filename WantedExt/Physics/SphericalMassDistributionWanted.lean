/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Gravitational field and circular velocity of a spherical mass distribution -/

open MeasureTheory Set

namespace WantedExt.Physics

open Real

/-- Let `G > 0` and let the radial density `ρ` be measurable and nonnegative on `[0, ∞)`,
bounded on every compact subinterval of `(0, ∞)`, with
`∫₀∞ ρ(s) min(s², 1) ds < ∞`. Values of `ρ` at negative radii are unused.
Set `M r = 4 * π * ∫ s in 0..r, ρ s * s ^ 2`. This mass integral converges for every `r > 0`.
In Euclidean three-space with Lebesgue measure, the Newtonian field
`g x = (-G) • ∫ y, (ρ ‖y‖ / ‖x - y‖ ^ 3) • (x - y)` converges absolutely for `x ≠ 0` and equals
`(-(G * M ‖x‖ / ‖x‖ ^ 3)) • x`. It is radial and inward, allowing zero field, and the absolutely
convergent contribution from `‖y‖ > ‖x‖` vanishes. For `‖x‖ = r`, the circular speed
`v_c = √(r * ‖g x‖)` equals `√(G * M r / r)` and satisfies `v_c ^ 2 = G * M r / r`.

Source: J. Bovy, *Dynamics and Astrophysics of Galaxies*, Sections 2.2 (Newton's shell theorems)
and 2.4 (circular velocities of spherical potentials).
Bovy gives the shell law and circular-speed formulas. The source does not prove the
absolute-convergence statement under the weighted integrability hypothesis used here.

https://galaxiesbook.org/chapters/I-01.-Gravitation_2-Spherical-systems:-Newton's-shell-theorems.html
https://galaxiesbook.org/chapters/I-01.-Gravitation_4-Examples-of-spherical-potentials.html -/
public theorem_wanted sphericalMassDistribution_field_circularVelocity {G : ℝ} (hG : 0 < G)
    (ρ : ℝ → ℝ) (hρmeas : Measurable (fun s : Ici (0 : ℝ) => ρ s))
    (hρnonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ ρ s)
    (hρbounded : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (ρ '' Icc a b))
    (hρintegrable : IntegrableOn (fun s => ρ s * min (s ^ 2) 1) (Ici (0 : ℝ))) :
    let M : ℝ → ℝ := fun r => 4 * π * ∫ s in (0 : ℝ)..r, ρ s * s ^ 2
    let K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun x y => (ρ ‖y‖ / ‖x - y‖ ^ 3) • (x - y)
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      (-G) • ∫ y, K x y
    (∀ r : ℝ, 0 < r → IntervalIntegrable (fun s => ρ s * s ^ 2) volume 0 r ∧ 0 ≤ M r) ∧
    ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      Integrable (K x) ∧
      g x = (-(G * M ‖x‖ / ‖x‖ ^ 3)) • x ∧
      (∃ c : ℝ, 0 ≤ c ∧ g x = (-c) • x) ∧
      IntegrableOn (K x) {y | ‖x‖ < ‖y‖} ∧
      (-G) • (∫ y in {y : EuclideanSpace ℝ (Fin 3) | ‖x‖ < ‖y‖}, K x y) = 0 ∧
      ∀ r : ℝ, ‖x‖ = r →
        let v_c : ℝ := √(r * ‖g x‖)
        v_c = √(G * M r / r) ∧ v_c ^ 2 = G * M r / r

end WantedExt.Physics
