/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The Lane–Emden equation of a polytropic star -/

open MeasureTheory Set

namespace WantedExt.Physics

open Real

/-- Let `n > 0`, `K > 0`, `G > 0` and `ρc > 0` (real numbers), and define the length scale
`α = √((n + 1) * K * ρc ^ (1 / n - 1) / (4 * π * G))` (real power). Let `ξ₁ > 0` and let
`θ : ℝ → ℝ` be positive on `[0, ξ₁)`, continuously differentiable on `[0, ξ₁)` (one-sided at `0`)
and twice continuously differentiable on `(0, ξ₁)`. Put `ρ r = ρc * θ (r / α) ^ n`,
`P r = K * ρ r ^ (1 + 1 / n)` and `m r = ∫ s in 0..r, 4 * π * s ^ 2 * ρ s`. Then `P` and `ρ` satisfy
hydrostatic equilibrium `dP/dr = -G * m r * ρ r / r ^ 2` on `(0, α * ξ₁)` with `ρ 0 = ρc` and
`ρ' 0 = 0` (derivative on `[0, ∞)`) if and only if `θ` solves the Lane–Emden equation
`(1 / ξ ^ 2) * d/dξ (ξ ^ 2 * θ' ξ) = -θ ξ ^ n` on `(0, ξ₁)` with `θ 0 = 1` and `θ' 0 = 0`
(derivative on `[0, ∞)`). In that case `m (α * ξ) = -4 * π * α ^ 3 * ρc * ξ ^ 2 * θ' ξ` for
`ξ ∈ (0, ξ₁)`.

The equation of state is mechanical only: it ties pressure to density without reference to
temperature. The structure depends on `K`, `ρc` and `G` only through `α` and `ρc`.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht University
(2011), Section 4.1, Eqs. (4.1)–(4.7) and (4.12); MIT OpenCourseWare 8.284 *Modern Astrophysics*
(2006), sessions 9 and 11.

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf -/
public theorem_wanted laneEmden_equation {n K G ρc ξ₁ : ℝ} (hn : 0 < n) (hK : 0 < K) (hG : 0 < G)
    (hρc : 0 < ρc) (hξ₁ : 0 < ξ₁) (θ : ℝ → ℝ) (hθpos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ)
    (hθ1 : ContDiffOn ℝ 1 θ (Ico 0 ξ₁)) (hθ2 : ContDiffOn ℝ 2 θ (Ioo 0 ξ₁)) :
    let α : ℝ := √((n + 1) * K * ρc ^ (1 / n - 1) / (4 * π * G))
    let ρ : ℝ → ℝ := fun r => ρc * θ (r / α) ^ n
    let P : ℝ → ℝ := fun r => K * ρ r ^ (1 + 1 / n)
    let m : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s
    ((∀ r ∈ Ioo 0 (α * ξ₁), deriv P r = -G * m r * ρ r / r ^ 2) ∧ ρ 0 = ρc ∧
        derivWithin ρ (Ici 0) 0 = 0 ↔
      (∀ ξ ∈ Ioo 0 ξ₁, 1 / ξ ^ 2 * deriv (fun s => s ^ 2 * deriv θ s) ξ = -θ ξ ^ n) ∧
        θ 0 = 1 ∧ derivWithin θ (Ici 0) 0 = 0) ∧
    (((∀ ξ ∈ Ioo 0 ξ₁, 1 / ξ ^ 2 * deriv (fun s => s ^ 2 * deriv θ s) ξ = -θ ξ ^ n) ∧
        θ 0 = 1 ∧ derivWithin θ (Ici 0) 0 = 0) →
      ∀ ξ ∈ Ioo 0 ξ₁, m (α * ξ) = -4 * π * α ^ 3 * ρc * ξ ^ 2 * deriv θ ξ)

end WantedExt.Physics
