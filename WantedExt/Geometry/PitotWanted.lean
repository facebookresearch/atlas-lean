/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

/-!
# Pitot's theorem and its converse

A convex quadrilateral admits an inscribed circle exactly when its two pairs of opposite sides
have equal total lengths.
-/

@[expose] public section

open EuclideanGeometry
open scoped Affine

namespace MathlibExt.Geometry.PitotWanted

/-- **Pitot's theorem and its converse.** For four points in the Euclidean plane whose diagonals
meet at a point strictly between both pairs of endpoints, a positive-radius incircle exists if
and only if the sums of opposite side lengths are equal. Each contact lies on the closed side:
`IsTangentAt` says that it is on the circle and the supporting line, with the radius perpendicular
to that line, so it is the perpendicular foot and the center-to-line distance is the radius.

Sources: K. S. Kedlaya, *Geometry Unbound*, 17 January 2006, Theorem 8.3.1,
https://kskedlaya.org/geometryunbound/gu-060118.pdf; P. Yiu, *Euclidean Geometry*, Florida Atlantic
University (2001), Theorem 10.3.1. -/
theorem_wanted exists_incircle_iff_opposite_dist_add_eq
    (a b c d : EuclideanSpace ℝ (Fin 2))
    (hconvex : ∃ o, Sbtw ℝ a o c ∧ Sbtw ℝ b o d) :
    (∃ s : Sphere (EuclideanSpace ℝ (Fin 2)), 0 < s.radius ∧
      (∃ p, s.IsTangentAt p (line[ℝ, a, b]) ∧ Wbtw ℝ a p b) ∧
      (∃ p, s.IsTangentAt p (line[ℝ, b, c]) ∧ Wbtw ℝ b p c) ∧
      (∃ p, s.IsTangentAt p (line[ℝ, c, d]) ∧ Wbtw ℝ c p d) ∧
      (∃ p, s.IsTangentAt p (line[ℝ, d, a]) ∧ Wbtw ℝ d p a)) ↔
      dist a b + dist c d = dist b c + dist d a

end MathlibExt.Geometry.PitotWanted
