/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.VerticalRayParity
public import WantedExt.Geometry.SegmentVisibilityShared

/-!
# Separation by the parity of vertical-ray crossings

The vertical ray is used only off the polygon and away from every vertex abscissa. The crossing
count indexes the polygon's actual cyclic edges, including its last-to-first edge.
-/

public section

namespace EuclideanGeometry

open MathlibExt.Geometry.SegmentVisibilityShared

/-- For a simple polygon, upward-ray parity is constant on eligible points of each component
of the complement. At a relative-interior point of a nonvertical edge, away from the vertex
verticals, all sufficiently small positive vertical displacements give eligible points on the
two sides with opposite parity. In particular two eligible points with opposite parity belong
to different components. Components are those of the whole complement, not of the smaller
set where the ray test is defined.

Source: J. Erickson, *Computational Topology* (2023), chapter 1, §1.2, Lemma ≥2. -/
public theorem_wanted simplePolygon_verticalRayParity_separation {n : ℕ}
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
