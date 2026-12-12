/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimplicialSphereFaceCountBounds

open Finset
open MathlibExt.Combinatorics
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.SimplicialSphereShared
open MathlibExt.Combinatorics.VertexScheme
open MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted.Combinatorics
  UpperBoundSimplicialSpheresProblem

namespace MathlibExtTest.Combinatorics.SimplicialSphereFaceCountBounds

/-- The two points `0` and `1` of the real line: a zero-dimensional sphere. -/
private def twoPoints : Geometry.SimplicialComplex ℝ ℝ where
  faces := {{0}, {1}}
  isRelLowerSet_faces := by
    rintro a (rfl | rfl) <;>
    · refine ⟨singleton_nonempty _, fun b hb hne => ?_⟩
      rcases subset_singleton_iff.1 hb with rfl | rfl
      · exact absurd hne (by simp)
      · simp
  indep := by
    rintro s (rfl | rfl) <;> exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro s t (rfl | rfl) (rfl | rfl) <;> simp

private lemma twoPoints_faces_finite : twoPoints.faces.Finite :=
  (Set.finite_singleton _).insert _

-- The vertex scheme of two points has two members with one element, whose union has two
-- elements.
example : (facesOfCard (vertexScheme twoPoints) 1).card = 2 := by
  rw [card_facesOfCard_vertexScheme_one twoPoints_faces_finite,
    show twoPoints.vertices = {0, 1} by
      ext x; simp [Geometry.SimplicialComplex.mem_vertices, twoPoints]]
  exact Set.ncard_pair zero_ne_one

example : ((vertexScheme twoPoints).biUnion id).card = twoPoints.vertices.ncard :=
  card_biUnion_vertexScheme twoPoints_faces_finite

-- The upper bound theorem from the Euler relations of the vertex scheme and the h-vector bounds.
example {d n k : ℕ} (X : FiniteSimplicialSphere d)
    (hE : EulerianComplex.IsEulerian (vertexScheme X.K) d)
    (hle : ∀ j ≤ d, hVector X j ≤ ((faceCount X 0 - d - 1 + j).choose j : ℤ))
    (hn : faceCount X 0 = n) (hk : k < d) :
    faceCount X k ≤ cyclicPolytopeFaceCount n d k :=
  hn ▸ faceCount_le_cyclicPolytopeFaceCount_of_isEulerian X hE hle hk

example {d : ℕ} (X : FiniteSimplicialSphere d) :
    faceCount X 0 = (facesOfCard (vertexScheme X.K) 1).card ∧
      faceCount X 0 = X.K.vertices.ncard :=
  ⟨faceCount_eq_card_facesOfCard X 0, faceCount_zero_eq_ncard_vertices X⟩

end MathlibExtTest.Combinatorics.SimplicialSphereFaceCountBounds
