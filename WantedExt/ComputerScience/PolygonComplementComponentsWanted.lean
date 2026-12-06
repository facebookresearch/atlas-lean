/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.VerticalRayParity
public import MathlibExt.Geometry.SegmentVisibilitySharedDefs

/-!
# Separation by the parity of vertical-ray crossings

The vertical ray is used only off the polygon and away from every vertex abscissa. The crossing
count indexes the polygon's actual cyclic edges, including its last-to-first edge.
-/

public section

namespace EuclideanGeometry

open MathlibExt.Geometry.SegmentVisibilityShared

/-- A point is *eligible* if it is off the boundary of the simple polygon and its x-coordinate
is different from that of every vertex. Its parity is the parity of the number of cyclic edges
that meet the open upward vertical ray from the point (the ray excludes its starting point).

1. Eligible points in the same connected component of the boundary's complement have equal parity.
2. Let `z` lie in the relative interior of a nonvertical edge and on no vertical line through a
   vertex. For every sufficiently small `h > 0`, the points directly above and below `z` at
   vertical distance `h` are eligible and have opposite parity.
3. There exist two eligible points of opposite parity in distinct connected components of the
   boundary's complement. In particular, the complement has at least two connected components.

Sources: J. Erickson, *Computational Topology* (2023), chapter 1, §1.2, Lemma ≥2,
https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/01-simple-polygons.pdf;
R. E. Schwartz, *The polygonal Jordan curve theorem* (2020), §0.2, Lemma 0.5, and §0.3,
Lemma 0.6, http://www.math.brown.edu/reschwar/M1230/jordan.pdf.

The statement uses the existing polygon and ray-parity definitions and is adapted from
`EuclideanGeometry.simplePolygon_verticalRayParity_separation`. -/
public theorem_wanted simplePolygon_verticalRayParity_components {n : ℕ}
    {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v) :
    let exterior := (⋃ i, edge v i)ᶜ
    let regular := fun q : ℝ × ℝ ↦ ∀ j, q.1 ≠ (v j).1
    let eligible := fun q ↦ q ∈ exterior ∧ regular q
    let parity := verticalRayParity (edge v)
    (∀ p q, eligible p → eligible q → q ∈ connectedComponentIn exterior p → parity p = parity q) ∧
    (∀ i, (v i).1 ≠ (v (finRotate n i)).1 →
      ∀ z ∈ openSegment ℝ (v i) (v (finRotate n i)), regular z →
        ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo 0 ε,
          let above := (z.1, z.2 + h)
          let below := (z.1, z.2 - h)
          eligible above ∧ eligible below ∧ parity above ≠ parity below) ∧
    ∃ p q, eligible p ∧ eligible q ∧ parity p ≠ parity q ∧
      connectedComponentIn exterior p ≠ connectedComponentIn exterior q

end EuclideanGeometry
