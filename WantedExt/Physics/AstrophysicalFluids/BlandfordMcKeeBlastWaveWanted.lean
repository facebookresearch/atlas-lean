/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Blandford–McKee ultrarelativistic blast wave -/

open Filter Topology

namespace WantedExt.Physics.AstrophysicalFluids

open Real

@[expose] public section

/-- Exact shock-frame jump conditions (units `c = 1`) for a shock of Lorentz factor `Γ` moving
into a cold upstream at rest with proper number density `n₁` and enthalpy density `w₁`, with
downstream lab-frame Lorentz factor `γ₂`, proper number density `n₂` and proper energy density
`e₂`, equation of state `p₂ = e₂/3` (so `w₂ = 4e₂/3`). With `βₛ = √(1 - Γ⁻²)`,
`β₂ = √(1 - γ₂⁻²)`, shock-frame downstream speed `v' = (βₛ - β₂)/(1 - βₛβ₂)` and
`γ' = (1 - v'²)^(-1/2)`, it asserts `1 < γ₂ < Γ`, `n₂, e₂ > 0`, subsonic downstream flow
relative to the shock (`v'² < 1/3`, excluding the unphysical supersonic branch), and continuity of
particle, energy and momentum flux: `n₁Γβₛ = n₂γ'v'`, `w₁Γ²βₛ = w₂γ'²v'`,
`w₁Γ²βₛ² = w₂γ'²v'² + p₂`. -/
def fluidRelShockJump (n₁ w₁ Γ γ₂ n₂ e₂ : ℝ) : Prop :=
  let βs := Real.sqrt (1 - 1 / Γ ^ 2)
  let β₂ := Real.sqrt (1 - 1 / γ₂ ^ 2)
  let v' := (βs - β₂) / (1 - βs * β₂)
  let γ' := 1 / Real.sqrt (1 - v' ^ 2)
  1 < γ₂ ∧ γ₂ < Γ ∧ 0 < n₂ ∧ 0 < e₂ ∧ v' ^ 2 < 1 / 3 ∧
    n₁ * Γ * βs = n₂ * γ' * v' ∧
    w₁ * Γ ^ 2 * βs = (4 * e₂ / 3) * γ' ^ 2 * v' ∧
    w₁ * Γ ^ 2 * βs ^ 2 = (4 * e₂ / 3) * γ' ^ 2 * v' ^ 2 + e₂ / 3

end

/-- **Blandford–McKee ultrarelativistic blast wave** (`c = 1`). Let `n₁, w₁, E > 0`.

* Jump conditions: the exact jump conditions `fluidRelShockJump` are solvable for all large `Γ`,
  and every solution family satisfies `γ₂²/Γ² → 1/2`, `e₂/(Γ²w₁) → 2` and
  `γ₂n₂/(Γ²n₁) → 2` as `Γ → ∞` (the leading-order relations `γ₂² = Γ²/2`, `e₂ = 2Γ²w₁`,
  `γ₂n₂ = 2Γ²n₁`).
* Self-similar solution: put `Γ(t)² = 17E/(8πw₁t³)`, `χ = (1 + 8Γ²)(1 - r/t)` and, for `χ ≥ 1`,
  `p = (2/3)w₁Γ²χ^(-17/12)`, `γ² = ½Γ²χ⁻¹`, `γn = 2n₁Γ²χ^(-7/4)`, with `e = 3p`, `w = 4p`,
  `β = √(1 - γ⁻²)`. At each fixed `χ₀ > 1`, along `r = t(1 - χ₀/(1 + 8Γ²))` as `t → 0⁺`
  (so `Γ → ∞`), the residuals of the spherical relativistic conservation laws
  `∂ₜ(γn) + r⁻²∂ᵣ(r²γnβ)`, `∂ₜ(wγ² - p) + r⁻²∂ᵣ(r²wγ²β)` and
  `∂ₜ(wγ²β) + r⁻²∂ᵣ(r²wγ²β²) + ∂ᵣp` satisfy: the number residual is `o(n₁Γ²/t)`, the energy
  residual is `o(w₁Γ⁴/t)`, and energy minus momentum residual is `o(w₁Γ²/t)`; these are the
  orders at which the equations constrain the profiles, so the equations hold to leading order
  in `Γ⁻²`; and the lab-frame energy
  `∫₀^{R(t)} (wγ² - p) 4πr² dr` behind the shock `R(t) = t(1 - 1/(1 + 8Γ²))` tends to `E`.

Source: R. D. Blandford and C. F. McKee, "Fluid dynamics of relativistic blast waves", Physics of
Fluids 19 (1976), 1130–1138, doi:10.1063/1.861619. -/
public theorem_wanted blandford_mckee_blast_wave (n₁ w₁ E : ℝ) (hn₁ : 0 < n₁) (hw₁ : 0 < w₁)
    (hE : 0 < E) :
    let Gsq : ℝ → ℝ := fun t => 17 * E / (8 * π * w₁ * t ^ 3)
    let χ : ℝ → ℝ → ℝ := fun r t => (1 + 8 * Gsq t) * (1 - r / t)
    let p : ℝ → ℝ → ℝ := fun r t => (2 / 3) * w₁ * Gsq t * χ r t ^ (-(17 / 12 : ℝ))
    let gsq : ℝ → ℝ → ℝ := fun r t => (1 / 2) * Gsq t * (χ r t)⁻¹
    let N : ℝ → ℝ → ℝ := fun r t => 2 * n₁ * Gsq t * χ r t ^ (-(7 / 4 : ℝ))
    let β : ℝ → ℝ → ℝ := fun r t => Real.sqrt (1 - 1 / gsq r t)
    let Rn : ℝ → ℝ → ℝ := fun r t =>
      deriv (fun s => N r s) t + (r ^ 2)⁻¹ * deriv (fun x => x ^ 2 * N x t * β x t) r
    let Re : ℝ → ℝ → ℝ := fun r t =>
      deriv (fun s => 4 * p r s * gsq r s - p r s) t +
        (r ^ 2)⁻¹ * deriv (fun x => x ^ 2 * (4 * p x t * gsq x t * β x t)) r
    let Rm : ℝ → ℝ → ℝ := fun r t =>
      deriv (fun s => 4 * p r s * gsq r s * β r s) t +
        (r ^ 2)⁻¹ * deriv (fun x => x ^ 2 * (4 * p x t * gsq x t * β x t ^ 2)) r +
        deriv (fun x => p x t) r
    let rOf : ℝ → ℝ → ℝ := fun χ₀ t => t * (1 - χ₀ / (1 + 8 * Gsq t))
    -- jump conditions in the ultrarelativistic limit
    ((∃ Γ₀ : ℝ, ∀ Γ : ℝ, Γ₀ < Γ → ∃ γ₂ n₂ e₂ : ℝ, fluidRelShockJump n₁ w₁ Γ γ₂ n₂ e₂) ∧
      ∀ γ₂ n₂ e₂ : ℝ → ℝ,
        (∀ᶠ Γ in atTop, fluidRelShockJump n₁ w₁ Γ (γ₂ Γ) (n₂ Γ) (e₂ Γ)) →
        Tendsto (fun Γ => γ₂ Γ ^ 2 / Γ ^ 2) atTop (𝓝 (1 / 2)) ∧
        Tendsto (fun Γ => e₂ Γ / (Γ ^ 2 * w₁)) atTop (𝓝 2) ∧
        Tendsto (fun Γ => γ₂ Γ * n₂ Γ / (Γ ^ 2 * n₁)) atTop (𝓝 2)) ∧
    -- the self-similar profiles solve the equations to leading order in `Γ⁻²`
    (∀ χ₀ : ℝ, 1 < χ₀ →
      Tendsto (fun t => t * Rn (rOf χ₀ t) t / (n₁ * Gsq t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => t * Re (rOf χ₀ t) t / (w₁ * Gsq t ^ 2)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => t * (Re (rOf χ₀ t) t - Rm (rOf χ₀ t) t) / (w₁ * Gsq t)) (𝓝[>] 0)
        (𝓝 0)) ∧
    -- energy conservation fixes the constant `17/(8π)`
    Tendsto (fun t => (∫ r in (0 : ℝ)..rOf 1 t,
        (4 * p r t * gsq r t - p r t) * (4 * π * r ^ 2)) / E) (𝓝[>] 0) (𝓝 1)

end WantedExt.Physics.AstrophysicalFluids
