/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt

/-! # Time dilation, length contraction and relativity of simultaneity -/

namespace WantedExt.Physics

/-- Fix `c > 0` and `|v| < c`, with `γ = 1 / √(1 - v² / c²)`. The standard Lorentz boost
from `S` to the frame `S'` moving at velocity `v` along the x-axis is
`x' = γ (x - v t)` and `t' = γ (t - v x / c²)`; transverse coordinates are unchanged.
For arbitrary two events, let `Δx`, `Δt`, `Δx'` and `Δt'` be their coordinate differences.

1. If `Δx' = 0`, then `Δt = γ Δt'` and `|Δt'| ≤ |Δt|`, with equality if and only if
   `v = 0` or `Δt' = 0`. No coincidence of transverse coordinates is required.
2. If `Δt = 0`, then `|Δx| = |Δx'| / γ`. For a rod at rest along the x-axis in `S'`,
   apply this to its endpoint measurements at one common time in `S`: its fixed primed
   endpoint coordinates give rest length `L₀ = |Δx'|` and measured length `L = |Δx|`.
3. If `Δt = 0`, then `Δt' = -γ v Δx / c²`, which is nonzero if and only if
   `v ≠ 0` and `Δx ≠ 0`.
4. The longitudinal interval is invariant:
   `c² Δt'² - Δx'² = c² Δt² - Δx²`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 15-4–15-7 and 16-2,
https://www.feynmanlectures.caltech.edu/I_15.html and
https://www.feynmanlectures.caltech.edu/I_16.html;
A. Einstein, *Zur Elektrodynamik bewegter Körper*, Annalen der Physik 322 (1905), 891–921,
https://doi.org/10.1002/andp.19053221004. -/
public theorem_wanted lorentzBoost_kinematics (c v : ℝ) (hc : 0 < c) (hv : |v| < c) :
    let γ : ℝ := 1 / Real.sqrt (1 - v ^ 2 / c ^ 2)
    ∀ x₁ t₁ y₁ z₁ x₂ t₂ y₂ z₂ : ℝ,
      let e₁' : ℝ × ℝ × ℝ × ℝ :=
        (γ * (x₁ - v * t₁), γ * (t₁ - v * x₁ / c ^ 2), y₁, z₁)
      let e₂' : ℝ × ℝ × ℝ × ℝ :=
        (γ * (x₂ - v * t₂), γ * (t₂ - v * x₂ / c ^ 2), y₂, z₂)
      let Δx : ℝ := x₂ - x₁
      let Δt : ℝ := t₂ - t₁
      let Δx' : ℝ := e₂'.1 - e₁'.1
      let Δt' : ℝ := e₂'.2.1 - e₁'.2.1
      (e₁'.2.2 = (y₁, z₁) ∧ e₂'.2.2 = (y₂, z₂)) ∧
      (Δx' = 0 → Δt = γ * Δt' ∧ |Δt'| ≤ |Δt| ∧
        (|Δt| = |Δt'| ↔ v = 0 ∨ Δt' = 0)) ∧
      (Δt = 0 → |Δx| = |Δx'| / γ) ∧
      (Δt = 0 → Δt' = -γ * v * Δx / c ^ 2 ∧
        (Δt' ≠ 0 ↔ v ≠ 0 ∧ Δx ≠ 0)) ∧
      (c ^ 2 * Δt' ^ 2 - Δx' ^ 2 = c ^ 2 * Δt ^ 2 - Δx ^ 2)

end WantedExt.Physics
