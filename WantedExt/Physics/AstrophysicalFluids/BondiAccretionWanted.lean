/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Bondi spherical transonic accretion -/

open Filter Topology

namespace WantedExt.Physics.AstrophysicalFluids

open Real

/-- **Bondi spherical transonic accretion.** Let `G, M, K > 0`, `1 < γ < 5/3` and `ρ∞ > 0`.
A flow is a pair `(ρ, v)` on `r > 0` with `ρ > 0`, `v ≤ 0`, solving the steady spherical Euler
equations (`fluidSteadySpherical`) for the polytropic law `P = K ρ ^ γ`; the sound speed is
`c² = γ K ρ ^ (γ - 1)` and `c∞² = γ K ρ∞ ^ (γ - 1)`.

* Every flow with `ρ → ρ∞` and `v → 0` as `r → ∞` has a constant accretion rate `Ṁ ≥ 0` with
  `4π r² ρ |v| = Ṁ` and the Bernoulli integral `v²/2 + c²/(γ-1) - GM/r = c∞²/(γ-1)`.
* Write `Ṁ = 4π λ (GM)² ρ∞ c∞⁻³` and `λₛ = ¼ (2/(5-3γ)) ^ ((5-3γ)/(2(γ-1)))`. For `λ > λₛ` no
  flow on all of `r > 0` has these two integrals; for `0 < λ < λₛ` every such flow is subsonic
  everywhere or supersonic everywhere.
* For `λ = λₛ`: every smooth sonic crossing occurs at `rₛ = GM/(2cₛ²)` with
  `cₛ² = 2c∞²/(5-3γ)`; exactly two flows (distinct velocity profiles) cross the sonic point;
  exactly one of them has `v → 0` at infinity, and it is supersonic for `r < rₛ` and subsonic for
  `r > rₛ`; the corresponding rate is `Ṁ = π (GM)² ρ∞ c∞⁻³ (2/(5-3γ)) ^ ((5-3γ)/(2(γ-1)))`.

Source: H. Bondi, "On spherically symmetrical accretion", Monthly Notices of the Royal
Astronomical Society 112 (1952), 195–204, doi:10.1093/mnras/112.2.195. -/
public theorem_wanted bondi_spherical_transonic_accretion
    (G M K γ ρinf : ℝ) (hG : 0 < G) (hM : 0 < M) (hK : 0 < K) (hγ1 : 1 < γ)
    (hγ2 : γ < 5 / 3) (hρinf : 0 < ρinf) :
    let P : ℝ → ℝ := fun ρ => K * ρ ^ γ
    let csq : ℝ → ℝ := fun ρ => γ * K * ρ ^ (γ - 1)
    let cinf : ℝ := Real.sqrt (csq ρinf)
    let IsFlow : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun ρ v =>
      (∀ r : ℝ, 0 < r → 0 < ρ r ∧ v r ≤ 0) ∧ fluidSteadySpherical G M P ρ v
    let HasIntegrals : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun Mdot ρ v =>
      ∀ r : ℝ, 0 < r → 4 * π * r ^ 2 * ρ r * |v r| = Mdot ∧
        v r ^ 2 / 2 + csq (ρ r) / (γ - 1) - G * M / r = cinf ^ 2 / (γ - 1)
    let lam : ℝ → ℝ := fun Mdot => Mdot * cinf ^ 3 / (4 * π * (G * M) ^ 2 * ρinf)
    let lamS : ℝ := (1 / 4) * (2 / (5 - 3 * γ)) ^ ((5 - 3 * γ) / (2 * (γ - 1)))
    let csS : ℝ := 2 / (5 - 3 * γ) * cinf ^ 2
    let rs : ℝ := G * M / (2 * csS)
    let MdotS : ℝ :=
      π * (G * M) ^ 2 * ρinf / cinf ^ 3 * (2 / (5 - 3 * γ)) ^ ((5 - 3 * γ) / (2 * (γ - 1)))
    -- the mass-flux and Bernoulli integrals
    (∀ ρ v : ℝ → ℝ, IsFlow ρ v → Tendsto ρ atTop (𝓝 ρinf) → Tendsto v atTop (𝓝 0) →
      ∃ Mdot : ℝ, 0 ≤ Mdot ∧ HasIntegrals Mdot ρ v) ∧
    -- `λ > λₛ`: no global solution
    (∀ Mdot : ℝ, lamS < lam Mdot → ∀ ρ v : ℝ → ℝ, ¬ (IsFlow ρ v ∧ HasIntegrals Mdot ρ v)) ∧
    -- `0 < λ < λₛ`: subsonic everywhere or supersonic everywhere
    (∀ Mdot : ℝ, 0 < lam Mdot → lam Mdot < lamS → ∀ ρ v : ℝ → ℝ, IsFlow ρ v →
      HasIntegrals Mdot ρ v →
      (∀ r : ℝ, 0 < r → v r ^ 2 < csq (ρ r)) ∨ (∀ r : ℝ, 0 < r → csq (ρ r) < v r ^ 2)) ∧
    -- `λ = λₛ`: the critical solution
    lam MdotS = lamS ∧
    (∀ ρ v : ℝ → ℝ, IsFlow ρ v → HasIntegrals MdotS ρ v → ∀ r₀ : ℝ, 0 < r₀ →
      v r₀ ^ 2 = csq (ρ r₀) → r₀ = rs ∧ csq (ρ r₀) = csS) ∧
    ∃ ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ,
      IsFlow ρ₁ v₁ ∧ HasIntegrals MdotS ρ₁ v₁ ∧ IsFlow ρ₂ v₂ ∧ HasIntegrals MdotS ρ₂ v₂ ∧
      v₁ rs ^ 2 = csS ∧ v₂ rs ^ 2 = csS ∧ (∃ r : ℝ, 0 < r ∧ v₁ r ≠ v₂ r) ∧
      (∀ ρ v : ℝ → ℝ, IsFlow ρ v → HasIntegrals MdotS ρ v →
        (∃ r₀ : ℝ, 0 < r₀ ∧ v r₀ ^ 2 = csq (ρ r₀)) →
        (∀ r : ℝ, 0 < r → v r = v₁ r) ∨ (∀ r : ℝ, 0 < r → v r = v₂ r)) ∧
      Tendsto v₁ atTop (𝓝 0) ∧ ¬ Tendsto v₂ atTop (𝓝 0) ∧
      (∀ r : ℝ, 0 < r → r < rs → csq (ρ₁ r) < v₁ r ^ 2) ∧
      (∀ r : ℝ, rs < r → v₁ r ^ 2 < csq (ρ₁ r))

end WantedExt.Physics.AstrophysicalFluids
