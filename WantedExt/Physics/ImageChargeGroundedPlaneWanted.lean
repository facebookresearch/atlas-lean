/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.InvNormHarmonic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Image charge above a grounded conducting plane -/

open Filter Topology MeasureTheory

namespace WantedExt.Physics

open Real

/-- A charge `q : ℝ` at `s = (0, 0, a)`, with `a > 0`, above a grounded plane has on
`H = {x | 0 ≤ x 2 ∧ x ≠ s}` the potential
`φ x = q / (4 * π * ε₀) * (‖x - s‖⁻¹ - ‖x - sImage‖⁻¹)`, where
`sImage = (0, 0, -a)` carries charge `-q`. The vacuum permittivity satisfies `ε₀ > 0`.
Coordinates `0, 1, 2` represent `x₁, x₂, x₃`; `plane u = (u 0, u 1, 0)` parametrizes the
plane with its ordinary two-dimensional Lebesgue measure. Then:

1. `φ` is harmonic in the open upper half-space away from `s`, vanishes on the plane, and
   tends to zero as `‖x‖ → ∞` within `H`.
2. The regular part `regular x = -(q / (4 * π * ε₀)) * ‖x - sImage‖⁻¹` is harmonic on
   the neighbourhood `Metric.ball s a` and agrees on `H` with
   `φ x - q / (4 * π * ε₀ * ‖x - s‖)`.
3. The field `E = -gradient φ` exists on the plane and is normal there, with
   `E₃ = -q * a / (2 * π * ε₀ * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ))`.
4. The induced density `σ u = ε₀ * (E (plane u)) 2` equals
   `-q * a / (2 * π * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ))`, is integrable,
   and has total charge `-q`.
5. Its Coulomb force integral at `s` is integrable and equals the force of the image charge.
   This force is `-(q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2)) • e₃`, has magnitude
   `q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2)`, and points strictly downward when `q ≠ 0`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books, 2010, Sections 6-7 and 6-8,
Eqs. (6.28)–(6.30), https://www.feynmanlectures.caltech.edu/II_06.html. -/
public theorem_wanted imageCharge_groundedPlane {a ε₀ : ℝ} (ha : 0 < a) (hε : 0 < ε₀)
    (q : ℝ) :
    let s : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, a]
    let sImage : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, -a]
    let H : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 ≤ x 2 ∧ x ≠ s}
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      q / (4 * π * ε₀) * (‖x - s‖⁻¹ - ‖x - sImage‖⁻¹)
    let regular : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      -(q / (4 * π * ε₀)) * ‖x - sImage‖⁻¹
    let E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => -gradient φ x
    let plane : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun u => !₂[u 0, u 1, 0]
    let e₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => ε₀ * (E (plane u)) 2
    let forceDensity : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u =>
      (q * σ u / (4 * π * ε₀ * ‖s - plane u‖ ^ 3)) • (s - plane u)
    let F : EuclideanSpace ℝ (Fin 3) := ∫ u, forceDensity u
    InnerProductSpace.HarmonicOnNhd φ {x | 0 < x 2 ∧ x ≠ s} ∧
    (∀ u : EuclideanSpace ℝ (Fin 2), φ (plane u) = 0) ∧
    Tendsto φ ((comap (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) atTop) ⊓ 𝓟 H) (𝓝 0) ∧
    InnerProductSpace.HarmonicOnNhd regular (Metric.ball s a) ∧
    (∀ x ∈ H, regular x = φ x - q / (4 * π * ε₀ * ‖x - s‖)) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      HasGradientAt φ (-(E (plane u))) (plane u) ∧
      E (plane u) =
        (-q * a / (2 * π * ε₀ * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ))) • e₃) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      σ u = -q * a / (2 * π * (a ^ 2 + u 0 ^ 2 + u 1 ^ 2) ^ (3 / 2 : ℝ))) ∧
    Integrable σ ∧
    (∫ u, σ u) = -q ∧
    Integrable forceDensity ∧
    F = (q * (-q) / (4 * π * ε₀ * ‖s - sImage‖ ^ 3)) • (s - sImage) ∧
    F = -(q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2)) • e₃ ∧
    ‖F‖ = q ^ 2 / (4 * π * ε₀ * (2 * a) ^ 2) ∧
    (q ≠ 0 → F 2 < 0)

end WantedExt.Physics
