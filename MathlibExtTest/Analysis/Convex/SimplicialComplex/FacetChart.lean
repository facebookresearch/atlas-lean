/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Analysis.Convex.SimplicialComplex.StarDeformation
public import MathlibExt.Analysis.Convex.SimplicialComplex.FacetChart
public import MathlibExt.AlgebraicTopology.SingularHomology.Local

/-!
# Tests for Euclidean charts at barycenters of facets

The open triangle around the barycenter of the full triangle is homeomorphic to an open subset
of the plane, the open edge around the midpoint of an edge of the boundary of the triangle is
homeomorphic to an open subset of the line, and the latter chart yields an isomorphism of local
singular homology groups through `localSingularHomologyNeighborhoodIso`.
-/

@[expose] public section

open CategoryTheory

namespace MathlibExtTest.SimplicialComplex

open Geometry Geometry.SimplicialComplex

/-- The open triangle around the barycenter of the full triangle is a chart onto an open subset
of the plane. -/
example : ∃ (U : Set (simplexComplex triangle triangle_indep).space)
    (V : Set (EuclideanSpace ℝ (Fin 2))), IsOpen U ∧ IsOpen V ∧
      (⟨triangle.centroid ℝ id, centroid_mem_space (facets_subset
        (mem_facets_simplexComplex triangle triangle_indep triangle_nonempty))⟩ :
        (simplexComplex triangle triangle_indep).space) ∈ U ∧ Nonempty (U ≃ₜ V) := by
  have h := exists_isOpen_homeomorph_of_mem_facets (simplexComplex_faces_finite _ _)
    (mem_facets_simplexComplex triangle triangle_indep triangle_nonempty)
  rw [triangle_card] at h
  exact h

/-- The open edge around the midpoint of `baseEdge` is a chart of the boundary of the triangle
onto an open subset of the line. -/
theorem baseEdge_chart : ∃ (U : Set (boundaryComplex triangle triangle_indep).space)
    (V : Set (EuclideanSpace ℝ (Fin 1))), IsOpen U ∧ IsOpen V ∧
      (⟨baseEdge.centroid ℝ id, centroid_mem_space (facets_subset baseEdge_mem_facets)⟩ :
        (boundaryComplex triangle triangle_indep).space) ∈ U ∧ Nonempty (U ≃ₜ V) := by
  have h := exists_isOpen_homeomorph_of_mem_facets (boundaryComplex_faces_finite _ _)
    baseEdge_mem_facets
  rw [baseEdge_card] at h
  exact h

/-- The facet chart has the shape `localSingularHomologyNeighborhoodIso` consumes: the local
homology of the boundary of the triangle at the midpoint of `baseEdge` is isomorphic to the local
homology of the line at some point. -/
theorem baseEdge_localSingularHomology (G : AddCommGrpCat.{0}) (n : ℕ) :
    ∃ y : EuclideanSpace ℝ (Fin 1),
      Nonempty (AlgebraicTopology.localSingularHomology G n
          (TopCat.of (boundaryComplex triangle triangle_indep).space)
          ⟨baseEdge.centroid ℝ id, centroid_mem_space (facets_subset baseEdge_mem_facets)⟩ ≅
        AlgebraicTopology.localSingularHomology G n (TopCat.of (EuclideanSpace ℝ (Fin 1))) y) := by
  obtain ⟨U, V, hU, hV, hp, ⟨e⟩⟩ := baseEdge_chart
  exact ⟨(e ⟨_, hp⟩ : EuclideanSpace ℝ (Fin 1)),
    ⟨AlgebraicTopology.localSingularHomologyNeighborhoodIso G n
      (X := TopCat.of (boundaryComplex triangle triangle_indep).space)
      (Y := TopCat.of (EuclideanSpace ℝ (Fin 1))) hU hV e ⟨_, hp⟩
      isClosed_singleton isClosed_singleton⟩⟩

end MathlibExtTest.SimplicialComplex
