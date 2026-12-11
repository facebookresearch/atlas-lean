/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.UnitCircleIncidence.ArcDrawing

namespace MathlibExt.Geometry.UnitCircleIncidence

open MathlibExt.Geometry.SzemerediTrotter

/-- Consecutive points on a quarter arc are adjacent in the quarter-arc graph. -/
example (S Q : Finset (ℝ × ℝ)) (k : Fin 4) (a b : S)
    (h : IsQuarterStep S Q k (a : ℝ × ℝ) (b : ℝ × ℝ)) : (arcGraph S Q k).Adj a b :=
  (SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨fun hab => by obtain ⟨_, _, _, _, hlt, _⟩ := h; exact hlt.ne (by rw [hab]), Or.inl h⟩

/-- The quarter-arc graph has crossing number at most `|Q| ^ 2`. -/
example (S Q : Finset (ℝ × ℝ)) (k : Fin 4) :
    CrossingNumber (arcGraph S Q k) ≤ ((Q.card ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨D, -, -, -, hD⟩ := exists_quarterArcDrawing S Q k
  exact (iInf_le _ D).trans (by exact_mod_cast hD)

/-- The quarter-arc drawing places every point at itself and has vertex-disjoint crossings. -/
example (S Q : Finset (ℝ × ℝ)) (k : Fin 4) :
    ∃ D : GraphDrawing (arcGraph S Q k), (∀ v, D.vertexMap v = (v : ℝ × ℝ)) ∧
      ∀ x ∈ D.crossings, Disjoint (CrossingDeletion.firstEdge x).toFinset
        (CrossingDeletion.secondEdge x).toFinset := by
  obtain ⟨D, hv, -, hdisj, -⟩ := exists_quarterArcDrawing S Q k
  exact ⟨D, hv, hdisj⟩

open Classical in
/-- Incidences between points and unit circles are bounded by the edges of the four quarter-arc
graphs. -/
example (S Q : Finset (ℝ × ℝ)) :
    ((S ×ˢ Q).filter fun x => OnUnitCircle x.2 x.1).card ≤
      4 * Q.card + 2 * ∑ k : Fin 4, (arcGraph S Q k).edgeFinset.card :=
  incidences_le_arcEdges S Q

end MathlibExt.Geometry.UnitCircleIncidence
