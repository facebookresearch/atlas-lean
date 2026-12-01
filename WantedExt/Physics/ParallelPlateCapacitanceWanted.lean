/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Field of charged sheets and the parallel-plate capacitance -/

open Filter Topology MeasureTheory

namespace WantedExt.Physics

open Real

/-- Let `σ : ℝ` and `ε₀ > 0`, and work in `ℝ³` with coordinates indexed `0, 1, 2` for `x₁, x₂, x₃`
and `e₃` the third unit vector. For a uniform surface charge `σ` on the plane `x₃ = c₀`, let
`disk c₀ σ R x` be the Coulomb field at `x` of its part in the disk of radius `R` centred at
the foot `(x 0, x 1, c₀)` of `x`, that is
`(1 / (4 * π * ε₀)) • ∫ s in 0..R, ∫ θ in 0..2π, s * σ * ‖x - y‖⁻³ • (x - y)`
with `y = (x 0 + s * cos θ, x 1 + s * sin θ, c₀)`. Then:

1. for `x 2 ≠ c₀`, `disk c₀ σ R x` tends as `R → ∞` to `(σ / (2 * ε₀)) * sign (x 2 - c₀) • e₃`;
2. for densities `σ` on `x₃ = 0` and `-σ` on `x₃ = d`, `d > 0`, the superposed fields
   `disk 0 σ R x - disk d σ R x` tend, for `x 2 ∉ {0, d}`, to `(σ / ε₀) • e₃` if `0 < x 2 < d`
   and to `0` if `x 2 < 0` or `x 2 > d`;
3. the potential difference `V = ∫ t in 0..d, (σ / ε₀)` of that field across the gap is
   `σ * d / ε₀`, and for a plate of area `A > 0`, the charge `Q = σ * A` satisfies `Q = C * V` with
   `C = ε₀ * A / d`.

For finite plates this is the idealization that neglects the fringing field at the edges.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 5-6, Eqs. (5.3)–(5.6), and Section 6-10, Eqs. (6.33)–(6.34). -/
public theorem_wanted parallelPlate_capacitance {σ ε₀ : ℝ} (hε : 0 < ε₀) :
    let disk : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun c₀ σ R x => (1 / (4 * π * ε₀)) • ∫ s in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * π),
        s • σ • (‖x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c₀]‖ ^ 3)⁻¹ •
          (x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c₀])
    let e₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    (∀ (c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x 2 ≠ c₀ →
      Tendsto (fun R => disk c₀ σ R x) atTop
        (𝓝 ((σ / (2 * ε₀) * SignType.sign (x 2 - c₀)) • e₃))) ∧
    (∀ (d : ℝ) (x : EuclideanSpace ℝ (Fin 3)), 0 < d → x 2 ≠ 0 → x 2 ≠ d →
      Tendsto (fun R => disk 0 σ R x - disk d σ R x) atTop
        (𝓝 ((if 0 < x 2 ∧ x 2 < d then σ / ε₀ else 0) • e₃))) ∧
    ∀ (d A : ℝ), 0 < d → 0 < A →
      (∫ _t in (0 : ℝ)..d, σ / ε₀) = σ * d / ε₀ ∧ σ * A = ε₀ * A / d * (σ * d / ε₀)

end WantedExt.Physics
