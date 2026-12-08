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

/-! # The Mach cone of a supersonic point source -/

open Set

namespace WantedExt.Physics

/-- A point source moves at constant speed `v > 0` in a medium with wave speed `c > 0`.
At time `-s`, for `s > 0`, its position is `(-v * s, 0, 0)`, so its wavefront at time zero
is the Euclidean sphere `S s` with that centre and radius `c * s`.
For a point `p = (x, y, z)`, write `ρ p = sqrt (y² + z²)` for its distance from the x-axis.

If `c < v` and `0 < α < π / 2` with `sin α = c / v`, every wavefront lies in the closed
solid cone `K = {p | p 0 ≤ 0 ∧ ρ p ≤ -p 0 * tan α}`. Each wavefront meets its boundary
in precisely the circle `C s`, in the plane `x = -(v² - c²) * s / v` and with positive
radius `c * s * sqrt (v² - c²) / v`. The boundary of `K` excluding its vertex is the
envelope of the family: exactly the union of these contact circles for `s > 0`.

If `v ≤ c`, then for `0 < s' < s` the sphere `S s'` lies in the closed ball bounded by
`S s`. It lies in the open ball when `v < c`; when `v = c`, the two spheres intersect
exactly at the origin.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 51-1 and 51-2,
https://www.feynmanlectures.caltech.edu/I_51.html. Figure 51–1 and Eq. (51.1) give the supersonic
cone and its half-angle. The source does not prove the contact-circle coordinate formulas or the
nesting and single-point intersection for `v ≤ c`. -/
public theorem_wanted machCone_of_pointSource {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    let centre : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s => WithLp.toLp 2 ![-v * s, 0, 0]
    let S : ℝ → Set (EuclideanSpace ℝ (Fin 3)) :=
      fun s => Metric.sphere (centre s) (c * s)
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun p => Real.sqrt (p 1 ^ 2 + p 2 ^ 2)
    (c < v → ∀ α : ℝ, α ∈ Ioo 0 (Real.pi / 2) → Real.sin α = c / v →
      let K : Set (EuclideanSpace ℝ (Fin 3)) :=
        {p | p 0 ≤ 0 ∧ ρ p ≤ -p 0 * Real.tan α}
      let R : ℝ → ℝ := fun s => c * s * Real.sqrt (v ^ 2 - c ^ 2) / v
      let C : ℝ → Set (EuclideanSpace ℝ (Fin 3)) :=
        fun s => {p | p 0 = -(v ^ 2 - c ^ 2) * s / v ∧ ρ p = R s}
      IsClosed K ∧
      frontier K = {p | p 0 ≤ 0 ∧ ρ p = -p 0 * Real.tan α} ∧
      (∀ s : ℝ, 0 < s → S s ⊆ K ∧ 0 < R s ∧ S s ∩ frontier K = C s) ∧
      frontier K \ {0} = ⋃ (s : ℝ) (_hs : 0 < s), C s) ∧
    (v ≤ c → ∀ s' s : ℝ, 0 < s' → s' < s →
      S s' ⊆ Metric.closedBall (centre s) (c * s) ∧
      (v < c → S s' ⊆ Metric.ball (centre s) (c * s)) ∧
      (v = c → S s' ∩ S s = {0}))

end WantedExt.Physics
