/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.GreatCircleArrangement

open MathlibExt.Geometry

noncomputable section

namespace GreatCircleArrangementTest

local notation "Space" => EuclideanSpace ℝ (Fin 3)

private def emptyArrangement : GreatCircleArrangement where
  planes := ∅
  finrank_eq_two P hP := (Finset.notMem_empty P hP).elim

-- The empty arrangement has no edges, but a point of the sphere still belongs to a face.
example : emptyArrangement.edges = ∅ := by
  ext e
  simp [GreatCircleArrangement.edges, emptyArrangement]

example {x : Space} (hx : x ∈ Metric.sphere (0 : Space) 1) :
    connectedComponentIn (Metric.sphere (0 : Space) 1) x ∈ emptyArrangement.faces := by
  simpa [GreatCircleArrangement.faces, emptyArrangement] using
    (show ∃ y ∈ Metric.sphere (0 : Space) 1,
      connectedComponentIn (Metric.sphere (0 : Space) 1) x =
        connectedComponentIn (Metric.sphere (0 : Space) 1) y from ⟨x, hx, rfl⟩)

open Classical in
private def twoCircles (P Q : Submodule ℝ Space) (hP : Module.finrank ℝ P = 2)
    (hQ : Module.finrank ℝ Q = 2) : GreatCircleArrangement where
  planes := {P, Q}
  finrank_eq_two S hS := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact hP
    · exact hQ

-- Two different circles give ordinary vertices at their intersections.
example {P Q : Submodule ℝ Space} (hP : Module.finrank ℝ P = 2)
    (hQ : Module.finrank ℝ Q = 2) (hPQ : P ≠ Q) {x : Space}
    (hxP : x ∈ SphereGreatCircles.greatCircleSet 1 P)
    (hxQ : x ∈ SphereGreatCircles.greatCircleSet 1 Q) :
    (twoCircles P Q hP hQ).IsOrdinary x := by
  classical
  simp [GreatCircleArrangement.IsOrdinary, GreatCircleArrangement.planesThrough,
    twoCircles, Finset.filter_insert, Finset.filter_singleton, hxP, hxQ, hPQ]

-- A point on only one circle of a two-circle arrangement belongs to an edge, not a vertex.
example {P Q : Submodule ℝ Space} (hP : Module.finrank ℝ P = 2)
    (hQ : Module.finrank ℝ Q = 2) (hPQ : P ≠ Q) {x : Space}
    (hxP : x ∈ SphereGreatCircles.greatCircleSet 1 P)
    (hxQ : x ∉ SphereGreatCircles.greatCircleSet 1 Q) :
    let A := twoCircles P Q hP hQ
    ∃ e ∈ A.edges, x ∈ e := by
  classical
  let A := twoCircles P Q hP hQ
  let arcDomain := SphereGreatCircles.greatCircleSet 1 P \ A.vertices
  have hx : x ∈ arcDomain := by
    refine ⟨hxP, ?_⟩
    simp [A, GreatCircleArrangement.vertices, GreatCircleArrangement.planesThrough,
      twoCircles, Finset.filter_insert, Finset.filter_singleton, hxP, hxQ]
  refine ⟨connectedComponentIn arcDomain x, ⟨?_, P, ?_, x, hx, rfl⟩,
    mem_connectedComponentIn hx⟩
  · simp [twoCircles, hPQ]
  · simp [twoCircles]

end GreatCircleArrangementTest
