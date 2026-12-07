/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.LinearAlgebra.Ray

/-!
# Image of a circle under inversion
-/

@[expose] public section

namespace MathlibExt.Geometry.CircleInversionWanted

/-- Inversion with center `c` and positive radius `R` maps a circle with center `y` and
positive radius `ρ`, not passing through `c`, bijectively onto the circle with center
`c + (R ^ 2 / (dist y c ^ 2 - ρ ^ 2)) • (y - c)` and radius
`R ^ 2 * ρ / |dist y c ^ 2 - ρ ^ 2|`. The image circle also avoids `c`.

For `y = c`, the image has center `c` and radius `R ^ 2 / ρ`. For `y ≠ c`, its center
lies on the ray from `c` through `y` when `ρ < dist y c`, and on the opposite ray when
`dist y c < ρ`; it is not the inversion of `y`. Rays are expressed by `SameRay` on
displacement vectors. Mathlib's inversion fixes `c`, which is excluded from both circles.

Sources: K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Theorem 10.1.2,
https://kskedlaya.org/geometryunbound/gu-060118.pdf; R. A. Johnson, *Modern Geometry*,
Houghton Mifflin, 1929, §71, pp. 49–51; *Inversive geometry*, Wikipedia, sections
"Properties" and "Transforming circles into circles",
https://en.wikipedia.org/wiki/Inversive_geometry. -/
theorem_wanted inversion_bijOn_circle (c y : EuclideanSpace ℝ (Fin 2)) (R ρ : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hc : dist y c ≠ ρ) :
    let d := dist y c
    let c' := c + (R ^ 2 / (d ^ 2 - ρ ^ 2)) • (y - c)
    let ρ' := R ^ 2 * ρ / |d ^ 2 - ρ ^ 2|
    Set.BijOn (EuclideanGeometry.inversion c R) (Metric.sphere y ρ) (Metric.sphere c' ρ') ∧
      c ∉ Metric.sphere c' ρ' ∧
      (y = c → c' = c ∧ ρ' = R ^ 2 / ρ) ∧
      (y ≠ c →
        (ρ < d → SameRay ℝ (c' - c) (y - c)) ∧
        (d < ρ → SameRay ℝ (c' - c) (c - y)) ∧
        c' ≠ EuclideanGeometry.inversion c R y)

end MathlibExt.Geometry.CircleInversionWanted
