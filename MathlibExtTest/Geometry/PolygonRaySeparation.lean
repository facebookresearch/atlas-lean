/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.PolygonRaySeparation

/-!
# Consequences of polygon ray separation

These tests establish parity agreement on connected subsets of a simple polygon's complement,
distinct components at arbitrarily small vertical distances from a regular interior point of a
nonvertical edge, and failure of preconnectedness of the complement.

Source: J. Erickson, *Computational Topology* (2023), chapter 1, §1.2, Lemma ≥2.
-/

public section

namespace MathlibExtTest.Geometry.PolygonRaySeparation

open MathlibExt.Geometry.SegmentVisibilityShared EuclideanGeometry

example {n : ℕ} {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v)
    {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) (hsub : S ⊆ (⋃ i, edge v i)ᶜ)
    {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hpr : ∀ j, p.1 ≠ (v j).1) (hqr : ∀ j, q.1 ≠ (v j).1) :
    verticalRayParity (edge v) p = verticalRayParity (edge v) q := by
  exact (simplePolygon_verticalRayParity_separation hsimple).1 p q
    ⟨hsub hp, hpr⟩ ⟨hsub hq, hqr⟩ (hS.subset_connectedComponentIn hp hsub hq)

example {n : ℕ} {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v)
    (i : Fin n) (hi : (v i).1 ≠ (v (finRotate n i)).1)
    {z : ℝ × ℝ} (hz : z ∈ openSegment ℝ (v i) (v (finRotate n i)))
    (hreg : ∀ j, z.1 ≠ (v j).1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h ∈ Set.Ioo 0 δ,
      (z.1, z.2 + h) ∈ (⋃ j, edge v j)ᶜ ∧ (z.1, z.2 - h) ∈ (⋃ j, edge v j)ᶜ ∧
      verticalRayParity (edge v) (z.1, z.2 + h) ≠
        verticalRayParity (edge v) (z.1, z.2 - h) ∧
      connectedComponentIn (⋃ j, edge v j)ᶜ (z.1, z.2 + h) ≠
        connectedComponentIn (⋃ j, edge v j)ᶜ (z.1, z.2 - h) := by
  obtain ⟨hconst, hlocal, _⟩ := simplePolygon_verticalRayParity_separation hsimple
  obtain ⟨ε, hε, hcross⟩ := hlocal i hi z hz hreg
  let h := min ε δ / 2
  have hpos : 0 < h := half_pos (lt_min hε hδ)
  have hlt : h < min ε δ := half_lt_self (lt_min hε hδ)
  obtain ⟨hp, hq, hne⟩ := hcross h ⟨hpos, hlt.trans_le (min_le_left ε δ)⟩
  refine ⟨h, ⟨hpos, hlt.trans_le (min_le_right ε δ)⟩, hp.1, hq.1, hne, ?_⟩
  exact connectedComponentIn_ne_of_label_ne
    (eligible := {q : ℝ × ℝ | q ∈ (⋃ j, edge v j)ᶜ ∧ ∀ k, q.1 ≠ (v k).1})
    (label := verticalRayParity (edge v))
    (fun p hp q hq hc ↦ hconst p q hp hq hc) hp hq hq.1 hne

example {n : ℕ} {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v) :
    ¬ IsPreconnected (⋃ i, edge v i)ᶜ := by
  intro hconn
  obtain ⟨p, q, hp, hq, _, hne⟩ :=
    (simplePolygon_verticalRayParity_separation hsimple).2.2
  apply hne
  rw [hconn.connectedComponentIn hp.1, hconn.connectedComponentIn hq.1]

end MathlibExtTest.Geometry.PolygonRaySeparation
