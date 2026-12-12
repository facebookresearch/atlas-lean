/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.HopfUmlaufsatz
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Connected.Basic

open MeasureTheory Set
open MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz

namespace WantedExt.Physics

/-- Bredt's formulas for a single thin-walled closed cell with a regular, simple, `C¹`,
`2π`-periodic midline `ρ`, positive signed area `A`, continuous positive periodic thickness `t`,
and shear modulus `G > 0`. The shear flow `q = τ(p) * t(p)` is constant, and the twist rate `θ'`
satisfies the circuit compatibility condition. Put `Λ = ∮ ds / t`, let `T` be the moment about
zero, and put `J = 4 * A ^ 2 / Λ`. Then the moment about every point is `2 * A * q`,
`q = T / (2 * A)`, `τ(p) = T / (2 * A * t(p))`, and `T = G * J * θ'`.

The midline bounds an open, connected, bounded interior of area `A`. Counterclockwise traversal
is expressed by a winding-angle integral of `2π` about every interior point. No unit-speed or
constant-thickness assumption is made.

This is the thin-wall model: shear stress is tangent to the midline and uniform through the
thickness, longitudinal normal-stress gradients are neglected, and the section warps freely.
The compatibility condition expresses return of the axial warping displacement after one circuit.

Source: P. A. Lagace, *16.20 Structural Mechanics*, Handout #3, "Review of 'Basic' Torsion
Theory", MIT, Fall 2002, section "Thin-walled closed sections" (Handout 3-3).
https://ocw.mit.edu/courses/16-20-structural-mechanics-fall-2002/a58ea050460c29f7389ff55e084521ed_ho3.pdf -/
public theorem_wanted closed_cell_shear_flow_and_torsion_constant
    (ρ : ℝ → Plane) (t τ : ℝ → ℝ) (G q θ' : ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hρ_periodic : Function.Periodic ρ period)
    (hρ_regular : ∀ p : ℝ, velocity ρ p ≠ 0)
    (hρ_simple : InjOn ρ (Ico (0 : ℝ) period)) (hA : 0 < signedArea ρ)
    (ht : Continuous t) (ht_periodic : Function.Periodic t period)
    (ht_positive : ∀ p : ℝ, 0 < t p) (hG : 0 < G)
    (hflow : ∀ p : ℝ, τ p * t p = q)
    (hcompat : (∫ p in (0 : ℝ)..period, q / (G * t p) * ‖velocity ρ p‖) =
      2 * signedArea ρ * θ') :
    let A := signedArea ρ
    let Λ := ∫ p in (0 : ℝ)..period, ‖velocity ρ p‖ / t p
    let torque := fun O : Plane =>
      q * ∫ p in (0 : ℝ)..period, det2 (ρ p - O) (velocity ρ p)
    let T := torque 0
    let J := 4 * A ^ 2 / Λ
    (∃ U : Set Plane, IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      frontier U = range ρ ∧ (volume U).toReal = A ∧
      ∀ O ∈ U, (∫ p in (0 : ℝ)..period,
        det2 (ρ p - O) (velocity ρ p) / ‖ρ p - O‖ ^ 2) = 2 * Real.pi) ∧
    (∀ O : Plane, torque O = 2 * A * q) ∧
    q = T / (2 * A) ∧
    (∀ p : ℝ, τ p = T / (2 * A * t p)) ∧
    T = G * J * θ'

end WantedExt.Physics
