/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Affine
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace MathlibExt.Geometry.EllipseFocusDirectrixWanted

/-- The Euclidean plane with its usual inner product and metric. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- **Focus–directrix characterization of ellipses, including its converse.**
For `p > 0` and `0 < e < 1`, a unit normal `u` pointing from the directrix toward the
focus `F` determines the semimajor axis `a = e * p / (1 - e ^ 2)` and the second focus
`F' = (2 * e ^ 2 * p / (1 - e ^ 2)) • u +ᵥ F`. The focal separation is less than
`2 * a`, the complete focus–directrix and focal-sum loci agree, and their eccentricity
is `e = dist F F' / (2 * a)`.

The directrix is represented as the affine subspace through `(-p) • u +ᵥ F` with
direction `(ℝ ∙ u)ᗮ`. This specifies its perpendicularity and orientation, ensures
nonemptiness, and gives a line in the Euclidean plane. Its distance from `F` is `p`.

Conversely, for any foci `F`, `G` with `dist F G = 2 * c` and `0 < c < a`, the
directrix associated with `F` is perpendicular to the focal axis and passes through
the point `a ^ 2 / c` from the midpoint on the side of `F`. With `u` pointing from
`F` toward `G`, that point has displacement `-(a ^ 2 / c) • u` from the midpoint.
The parameters `e = c / a` and `p = a ^ 2 / c - c` recover the forward construction
and the same complete locus. The strict inequalities exclude coincident foci and
degenerate ellipses.

Sources: Wikipedia, *Ellipse*, section “Eccentricity and the directrix property”,
https://en.wikipedia.org/wiki/Ellipse; Wikipedia, *Conic section*, focus–directrix
property, https://en.wikipedia.org/wiki/Conic_section; S. L. Loney,
*The Elements of Coordinate Geometry*, Macmillan (1905), Arts. 196, 247, 250–252. -/
theorem_wanted ellipseFocusDirectrix_wanted :
    (∀ (F u : Plane) (ℓ : AffineSubspace ℝ Plane) (p e : ℝ),
      ‖u‖ = 1 → 0 < p → 0 < e → e < 1 →
      ℓ = AffineSubspace.mk' ((-p) • u +ᵥ F) (ℝ ∙ u)ᗮ →
      let a := e * p / (1 - e ^ 2)
      let F' := (2 * e ^ 2 * p / (1 - e ^ 2)) • u +ᵥ F
      Module.finrank ℝ ℓ.direction = 1 ∧
        Metric.infDist F (ℓ : Set Plane) = p ∧
        0 < a ∧ dist F F' < 2 * a ∧
        {X : Plane | dist X F = e * Metric.infDist X (ℓ : Set Plane)} =
          {X : Plane | dist X F + dist X F' = 2 * a} ∧
        e = dist F F' / (2 * a)) ∧
    (∀ (F G : Plane) (a c : ℝ),
      dist F G = 2 * c → 0 < c → c < a →
      ∃ u : Plane, ‖u‖ = 1 ∧ (2 * c) • u = G -ᵥ F ∧
        let e := c / a
        let p := a ^ 2 / c - c
        let ℓ := AffineSubspace.mk'
          ((-(a ^ 2 / c)) • u +ᵥ midpoint ℝ F G) (ℝ ∙ u)ᗮ
        Module.finrank ℝ ℓ.direction = 1 ∧
          Metric.infDist (midpoint ℝ F G) (ℓ : Set Plane) = a ^ 2 / c ∧
          ℓ = AffineSubspace.mk' ((-p) • u +ᵥ F) (ℝ ∙ u)ᗮ ∧
          Metric.infDist F (ℓ : Set Plane) = p ∧
          0 < e ∧ e < 1 ∧ 0 < p ∧
          a = e * p / (1 - e ^ 2) ∧
          G = (2 * e ^ 2 * p / (1 - e ^ 2)) • u +ᵥ F ∧
          {X : Plane | dist X F = e * Metric.infDist X (ℓ : Set Plane)} =
            {X : Plane | dist X F + dist X G = 2 * a} ∧
          e = dist F G / (2 * a))

end MathlibExt.Geometry.EllipseFocusDirectrixWanted
