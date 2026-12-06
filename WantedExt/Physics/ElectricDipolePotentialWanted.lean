/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Potential and field of an electric dipole -/

open Filter Topology Asymptotics

namespace WantedExt.Physics

open Real

/-- Work in `ℝ³` with the Euclidean structure, let `ε₀ > 0` and let `p ≠ 0` be a dipole moment, with
`e = ‖p‖⁻¹ • p`. For `d > 0` put charges `qd = ‖p‖ / d` at `(d / 2) • e` and `-qd` at
`-(d / 2) • e`,
with potential
`φd d r = qd / (4 * π * ε₀) * (1 / ‖r - (d / 2) • e‖ - 1 / ‖r + (d / 2) • e‖)`, and let
`φdip r = p ⬝ r / (4 * π * ε₀ * ‖r‖ ^ 3)` (inner product). Then:

1. for every `r ≠ 0`, `φd d r → φdip r` as `d → 0⁺`;
2. `φdip r = -(1 / (4 * π * ε₀)) * (the derivative of r ↦ 1 / ‖r‖ at r, applied to p)` for `r ≠ 0`
   (that is, `-(1 / (4 * π * ε₀)) * ⟪p, ∇ (1 / ‖·‖) r⟫`);
3. for `r ≠ 0` the field `-∇ φdip r` equals
   `(1 / (4 * π * ε₀ * ‖r‖ ^ 3)) • ((3 * ⟪p, r̂⟫) • r̂ - p)`, with `r̂ = ‖r‖⁻¹ • r`;
4. for fixed `d > 0`, `φd d r - φdip r = O (1 / ‖r‖ ^ 4)` as `‖r‖ → ∞`;
5. the convergence in 1 is not uniform near the origin, where `φdip` is singular: for every `ρ > 0`,
   `φd d` does not converge to `φdip` uniformly on `{r | 0 < ‖r‖ < ρ}` as `d → 0⁺`.

Not stated: how the implied constant in 4 varies with `d`; the page's remark that it is of order
`qd * d ^ 3` is an explanatory estimate. For 5, at `r = d • e` the error is
`‖p‖ / (12 * π * ε₀ * d ^ 2)`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 6-2, Eqs. (6.8), (6.13)–(6.15), and Section 6-4, Eq. (6.16). -/
public theorem_wanted electricDipole_potential_and_field {ε₀ : ℝ} (hε : 0 < ε₀)
    (p : EuclideanSpace ℝ (Fin 3)) (hp : p ≠ 0) :
    let e : EuclideanSpace ℝ (Fin 3) := ‖p‖⁻¹ • p
    let φd : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun d r =>
      ‖p‖ / d / (4 * π * ε₀) * (1 / ‖r - (d / 2) • e‖ - 1 / ‖r + (d / 2) • e‖)
    let φdip : EuclideanSpace ℝ (Fin 3) → ℝ := fun r => inner ℝ p r / (4 * π * ε₀ * ‖r‖ ^ 3)
    (∀ r : EuclideanSpace ℝ (Fin 3), r ≠ 0 → Tendsto (fun d => φd d r) (𝓝[>] 0) (𝓝 (φdip r))) ∧
    (∀ r : EuclideanSpace ℝ (Fin 3), r ≠ 0 →
      φdip r = -(1 / (4 * π * ε₀)) *
        inner ℝ p (gradient (fun x : EuclideanSpace ℝ (Fin 3) => 1 / ‖x‖) r)) ∧
    (∀ r : EuclideanSpace ℝ (Fin 3), r ≠ 0 →
      -gradient φdip r = (1 / (4 * π * ε₀ * ‖r‖ ^ 3)) •
        ((3 * inner ℝ p (‖r‖⁻¹ • r)) • (‖r‖⁻¹ • r) - p)) ∧
    (∀ d : ℝ, 0 < d →
      (fun r => φd d r - φdip r) =O[comap (fun r : EuclideanSpace ℝ (Fin 3) => ‖r‖) atTop]
        fun r => 1 / ‖r‖ ^ 4) ∧
    ∀ ρ : ℝ, 0 < ρ →
      ¬ TendstoUniformlyOn φd φdip (𝓝[>] 0) {r | 0 < ‖r‖ ∧ ‖r‖ < ρ}

end WantedExt.Physics
