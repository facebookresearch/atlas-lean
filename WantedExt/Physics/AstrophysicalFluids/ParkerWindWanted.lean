/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Parker transonic stellar wind -/

open Filter Topology Asymptotics

namespace WantedExt.Physics.AstrophysicalFluids

/-- **Parker transonic stellar wind.** Let `G, M, c > 0`, `r_c = GM/(2c²)`, and call a flow a
pair `(ρ, v)` on `r > 0` with `ρ > 0`, `v > 0` solving the steady spherical Euler equations
(`fluidSteadySpherical`) for the isothermal law `P = c² ρ`. Then:

* every flow has `ρ v r² = const` and the first integral
  `v²/c² - ln(v²/c²) = 4 ln(r/r_c) + 4 r_c/r + C` for a constant `C`;
* a flow reaching `v = c` does so only at `r = r_c`, and then `C = -3`;
* `(r_c, c)` is a saddle of the planar field `ṙ = r² (v² - c²)`, `v̇ = v (2c² r - GM)`: it is a
  zero whose Jacobian determinant is negative;
* exactly two flows (distinct velocity profiles) pass through `(r_c, c)`;
* exactly one flow (the wind) has `v < c` for `r < r_c`, `v > c` for `r > r_c` and `v`
  increasing; it satisfies `v ~ 2c √(ln(r/r_c))`, `ρ → 0` and `P = c² ρ → 0` as `r → ∞`;
* every everywhere-subsonic flow (breeze) has `v = O(r⁻²)` and `P → P∞ > 0` as `r → ∞`.

Source: E. N. Parker, "Dynamics of the interplanetary gas and magnetic fields", The Astrophysical
Journal 128 (1958), 664, doi:10.1086/146579. -/
public theorem_wanted parker_transonic_stellar_wind
    (G M c : ℝ) (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    let rc : ℝ := G * M / (2 * c ^ 2)
    let IsFlow : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun ρ v =>
      (∀ r : ℝ, 0 < r → 0 < ρ r ∧ 0 < v r) ∧
        fluidSteadySpherical G M (fun ρ => c ^ 2 * ρ) ρ v
    let Φ : ℝ → ℝ → ℝ := fun r v =>
      v ^ 2 / c ^ 2 - Real.log (v ^ 2 / c ^ 2) - 4 * Real.log (r / rc) - 4 * rc / r
    let X₁ : ℝ → ℝ → ℝ := fun r v => r ^ 2 * (v ^ 2 - c ^ 2)
    let X₂ : ℝ → ℝ → ℝ := fun r v => v * (2 * c ^ 2 * r - G * M)
    -- the two first integrals
    (∀ ρ v : ℝ → ℝ, IsFlow ρ v →
      (∃ A : ℝ, ∀ r : ℝ, 0 < r → ρ r * v r * r ^ 2 = A) ∧
      ∃ C : ℝ, ∀ r : ℝ, 0 < r → Φ r (v r) = C) ∧
    -- critical point and the value `C = -3`
    (∀ ρ v : ℝ → ℝ, IsFlow ρ v → ∀ r₀ : ℝ, 0 < r₀ → v r₀ = c →
      r₀ = rc ∧ ∀ r : ℝ, 0 < r → Φ r (v r) = -3) ∧
    -- the critical point is a saddle
    (X₁ rc c = 0 ∧ X₂ rc c = 0 ∧
      deriv (fun r => X₁ r c) rc * deriv (fun v => X₂ rc v) c -
        deriv (fun v => X₁ rc v) c * deriv (fun r => X₂ r c) rc < 0) ∧
    -- exactly two solution curves through it
    (∃ ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ, IsFlow ρ₁ v₁ ∧ IsFlow ρ₂ v₂ ∧ v₁ rc = c ∧ v₂ rc = c ∧
      (∃ r : ℝ, 0 < r ∧ v₁ r ≠ v₂ r) ∧
      ∀ ρ v : ℝ → ℝ, IsFlow ρ v → v rc = c →
        (∀ r : ℝ, 0 < r → v r = v₁ r) ∨ (∀ r : ℝ, 0 < r → v r = v₂ r)) ∧
    -- the unique transonic wind and its asymptotics
    (∃ vw : ℝ → ℝ,
      (∃ ρ : ℝ → ℝ, IsFlow ρ vw) ∧
      (∀ r : ℝ, 0 < r → r < rc → vw r < c) ∧ (∀ r : ℝ, rc < r → c < vw r) ∧
      StrictMonoOn vw (Set.Ioi 0) ∧
      (∀ ρ v : ℝ → ℝ, IsFlow ρ v → (∀ r : ℝ, 0 < r → r < rc → v r < c) →
        (∀ r : ℝ, rc < r → c < v r) → StrictMonoOn v (Set.Ioi 0) →
        ∀ r : ℝ, 0 < r → v r = vw r) ∧
      vw ~[atTop] (fun r => 2 * c * Real.sqrt (Real.log (r / rc))) ∧
      ∀ ρ : ℝ → ℝ, IsFlow ρ vw →
        Tendsto ρ atTop (𝓝 0) ∧ Tendsto (fun r => c ^ 2 * ρ r) atTop (𝓝 0)) ∧
    -- breezes
    (∀ ρ v : ℝ → ℝ, IsFlow ρ v → (∀ r : ℝ, 0 < r → v r < c) →
      v =O[atTop] (fun r : ℝ => (r ^ 2)⁻¹) ∧
      ∃ Pinf : ℝ, 0 < Pinf ∧ Tendsto (fun r => c ^ 2 * ρ r) atTop (𝓝 Pinf))

end WantedExt.Physics.AstrophysicalFluids
