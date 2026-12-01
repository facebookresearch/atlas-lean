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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Electric field of a uniformly charged ball -/

open MeasureTheory

namespace WantedExt.Physics

open Real

/-- Let `R > 0`, `Q : ℝ` and `ε₀ > 0`, and work in `ℝ³` with the Euclidean structure and Lebesgue
measure. Let `ρ y = 3 * Q / (4 * π * R ^ 3)` if `‖y‖ ≤ R` and `ρ y = 0` otherwise. The Coulomb
field and potential of `ρ` are
`E x = (1 / (4 * π * ε₀)) • ∫ y, ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)` and
`φ x = (1 / (4 * π * ε₀)) * ∫ y, ρ y / ‖x - y‖`. Both integrands are integrable for every `x`.
Then
`E x = (Q / (4 * π * ε₀ * R ^ 3)) • x` for `‖x‖ ≤ R`, `E x = (Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x` for
`‖x‖ ≥ R`, `φ x = Q / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2)` for `‖x‖ ≤ R` and
`φ x = Q / (4 * π * ε₀ * ‖x‖)` for `‖x‖ ≥ R`; the two formulas agree on the sphere `‖x‖ = R`.
Moreover `φ` is continuously differentiable with `E x = -∇ φ x` everywhere.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 4-7, Eq. (4.39) (exterior field), and Section 5-7, Eq. (5.7)
(interior field). -/
public theorem_wanted uniformlyChargedBall_field {R Q ε₀ : ℝ} (hR : 0 < R) (hε : 0 < ε₀) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => if ‖y‖ ≤ R then 3 * Q / (4 * π * R ^ 3) else 0
    let E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      (1 / (4 * π * ε₀)) • ∫ y, ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => 1 / (4 * π * ε₀) * ∫ y, ρ y / ‖x - y‖
    (∀ x, Integrable (fun y => ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)) ∧
      Integrable (fun y => ρ y / ‖x - y‖)) ∧
    (∀ x, ‖x‖ ≤ R → E x = (Q / (4 * π * ε₀ * R ^ 3)) • x) ∧
    (∀ x, R ≤ ‖x‖ → E x = (Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x) ∧
    (∀ x, ‖x‖ ≤ R → φ x = Q / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2)) ∧
    (∀ x, R ≤ ‖x‖ → φ x = Q / (4 * π * ε₀ * ‖x‖)) ∧
    ContDiff ℝ 1 φ ∧ ∀ x, E x = -gradient φ x

end WantedExt.Physics
