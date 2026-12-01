/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The tangent-point method for a rotation curve -/

open Set

namespace WantedExt.Physics

open Real

/-- Let a flat disk rotate about its centre with angular speed `Ω R` at radius `R`, where
`Ω : ℝ → ℝ` is strictly decreasing on `(0, ∞)`, and let all matter move on circular orbits in the
disk plane. An observer at radius `R₀ > 0` moves with the local circular velocity
`V₀ = Ω R₀ * R₀`. A sight line in the plane at longitude `l ∈ (0, π / 2)`, measured from the
direction to the centre, reaches the point at distance `s ≥ 0`, at radius
`Rad s = √(R₀ ^ 2 + s ^ 2 - 2 * R₀ * s * cos l)`, and the line-of-sight velocity of that point
relative to the observer is `v s = (Ω (Rad s) - Ω R₀) * R₀ * sin l`. Then:

1. `Rad s ≥ R₀ * sin l` for all `s ≥ 0`, with equality only at the tangent point
   `s = R₀ * cos l`;
2. `v` attains its maximum over `s ≥ 0` only at that tangent point, and the maximum is the
   terminal velocity `vt = (Ω (R₀ * sin l) - Ω R₀) * R₀ * sin l`, which is positive;
3. the circular speed `Ω R * R` at the tangent radius `R = R₀ * sin l` is `vt + V₀ * sin l`.

The fourth quadrant `l ∈ (-π / 2, 0)` is the mirror case and is not stated.

Source: N. M. McClure-Griffiths and J. M. Dickey, *Milky Way kinematics: measurements at the
subcentral point of the fourth quadrant*, arXiv:0708.0870v1 (2007), Eq. (1) and Section 4.3. -/
public theorem_wanted tangentPoint_rotationCurve {R₀ l : ℝ} (hR₀ : 0 < R₀) (hl : l ∈ Ioo 0 (π / 2))
    (Ω : ℝ → ℝ) (hΩ : StrictAntiOn Ω (Ioi 0)) :
    let Rad : ℝ → ℝ := fun s => √(R₀ ^ 2 + s ^ 2 - 2 * R₀ * s * cos l)
    let v : ℝ → ℝ := fun s => (Ω (Rad s) - Ω R₀) * R₀ * sin l
    let vt : ℝ := (Ω (R₀ * sin l) - Ω R₀) * R₀ * sin l
    (∀ s : ℝ, 0 ≤ s → R₀ * sin l ≤ Rad s ∧ (Rad s = R₀ * sin l ↔ s = R₀ * cos l)) ∧
    (∀ s : ℝ, 0 ≤ s → v s ≤ vt ∧ (v s = vt ↔ s = R₀ * cos l)) ∧ 0 < vt ∧
    Ω (R₀ * sin l) * (R₀ * sin l) = vt + Ω R₀ * R₀ * sin l

end WantedExt.Physics
