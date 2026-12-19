/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimplicialSphereVertexScheme

open Finset
open MathlibExt.Combinatorics
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.SimplicialSphereShared
open MathlibExt.Combinatorics.VertexScheme

namespace MathlibExtTest.Combinatorics.SimplicialSphereVertexScheme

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

private lemma toFinset_twoPoints :
    twoPoints_faces_finite.toFinset = {{0}, {1}} := by
  ext s
  simp [twoPoints]

example : IsSimplicialComplex (vertexScheme twoPoints) :=
  isSimplicialComplex_vertexScheme twoPoints_faces_finite

-- The vertex scheme has the empty face.
example : (facesOfCard (vertexScheme twoPoints) 0).card = 1 :=
  card_facesOfCard_vertexScheme_zero

-- Each vertex is a facet of the vertex scheme.
example : IsFacet (vertexScheme twoPoints) (({0} : Finset ℝ).image (vertexLabel twoPoints)) := by
  refine (isFacet_image_iff twoPoints_faces_finite (by simp [twoPoints])).2 ?_
  rw [Geometry.SimplicialComplex.mem_facets]
  refine ⟨by simp [twoPoints], fun t ht hst => ?_⟩
  rcases ht with rfl | rfl
  · rfl
  · simp at hst

-- The vertex scheme of two points is Eulerian of rank `2`, so its h-vector `(1, 1)` is symmetric.
private lemma twoPoints_isEulerian : EulerianComplex.IsEulerian (vertexScheme twoPoints) 1 := by
  classical
  rw [isEulerian_vertexScheme_iff twoPoints_faces_finite ⟨{0}, by simp [twoPoints]⟩,
    toFinset_twoPoints]
  refine ⟨fun s hs => ?_, by simp, fun s hs => ?_⟩
  · rcases Geometry.SimplicialComplex.facets_subset hs with rfl | rfl <;> simp
  · rcases hs with rfl | rfl <;>
      simp [sum_filter, sum_pair (show ({0} : Finset ℝ) ≠ {1} by simp)]

example : EulerianComplex.hVector (vertexScheme twoPoints) 1 0 =
    EulerianComplex.hVector (vertexScheme twoPoints) 1 1 :=
  EulerianComplex.hVector_eq_hVector_sub
    (isSimplicialComplex_vertexScheme twoPoints_faces_finite) twoPoints_isEulerian (by norm_num)

/-- The single point `0` of the real line: a ball, not a sphere. -/
private def point : Geometry.SimplicialComplex ℝ ℝ where
  faces := {{0}}
  isRelLowerSet_faces := by
    rintro a rfl
    refine ⟨singleton_nonempty 0, fun b hb hne => ?_⟩
    rcases subset_singleton_iff.1 hb with rfl | rfl
    · exact absurd hne (by simp)
    · rfl
  indep := by
    rintro s rfl
    exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro s t rfl rfl
    simp

-- Its Euler sum at the empty face is `1 - 1 = 0`, not `(-1)^1`, so it is not Eulerian.
example : ¬ EulerianComplex.IsEulerian (vertexScheme point) 1 := by
  classical
  have hK : point.faces.Finite := Set.finite_singleton _
  rw [isEulerian_vertexScheme_iff hK ⟨{0}, rfl⟩,
    show hK.toFinset = {{0}} by ext s; simp [point]]
  simp

-- For the complex with no faces, the empty set is a facet of its vertex scheme `{∅}`, although
-- the complex has no facet: `isFacet_vertexScheme_iff` needs a face.
example : IsFacet (vertexScheme (⊥ : Geometry.SimplicialComplex ℝ ℝ)) ∅ ∧
    (⊥ : Geometry.SimplicialComplex ℝ ℝ).facets = ∅ := by
  have hK : (⊥ : Geometry.SimplicialComplex ℝ ℝ).faces.Finite := by
    rw [Geometry.SimplicialComplex.faces_bot]; exact Set.finite_empty
  refine ⟨⟨empty_mem_vertexScheme, fun G hG _ => ?_⟩, Geometry.SimplicialComplex.facets_bot⟩
  rcases (mem_vertexScheme hK).1 hG with h | ⟨s, hs, _⟩
  · exact h
  · simp [Geometry.SimplicialComplex.faces_bot] at hs

-- The Dehn–Sommerville equations for a finite simplicial sphere, from the Euler relations of its
-- vertex scheme.
example {d j : ℕ} (X : FiniteSimplicialSphere d)
    (hE : EulerianComplex.IsEulerian (vertexScheme X.K) d) (hj : j ≤ d) :
    hVector X j = hVector X (d - j) :=
  hVector_eq_hVector_sub_of_isEulerian X hE hj

example {d : ℕ} (X : FiniteSimplicialSphere d) :
    faceCount X 0 = (facesOfCard (vertexScheme X.K) 1).card :=
  faceCount_eq_card_facesOfCard X 0

example {d : ℕ} (X : FiniteSimplicialSphere d) (i j : ℕ) :
    extendedFaceCount X i = (facesOfCard (vertexScheme X.K) i).card ∧
      hVector X j = EulerianComplex.hVector (vertexScheme X.K) d j :=
  ⟨extendedFaceCount_eq_card_facesOfCard X i, hVector_eq_hVector_vertexScheme X j⟩

end MathlibExtTest.Combinatorics.SimplicialSphereVertexScheme
