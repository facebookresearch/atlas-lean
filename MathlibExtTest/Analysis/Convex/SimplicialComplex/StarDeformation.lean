/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Analysis.Convex.SimplicialComplex.Barycentric
public import MathlibExt.Analysis.Convex.SimplicialComplex.StarDeformation
import Mathlib.Tactic.FinCases

/-!
# Tests for the star deformation away from a face

On the full triangle and on its boundary: the subcomplex away from the top face of a simplex is
its boundary, the subcomplex away from a vertex keeps the faces avoiding it, the subcomplex away
from a facet keeps all other faces, the barycenter of an edge is its midpoint, lies in the
complex and not in the subcomplex away from the edge, and the punctured complexes are homotopy
equivalent to the subcomplexes.
-/

@[expose] public section

namespace MathlibExtTest.SimplicialComplex

open Geometry Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Removing the top face of a full simplex leaves exactly the faces of its boundary. -/
theorem faces_simplexComplex_awayFrom (S : Finset E) (hS : AffineIndependent ℝ ((↑) : S → E)) :
    ((simplexComplex S hS).awayFrom S).faces = (boundaryComplex S hS).faces := by
  ext t
  simp only [mem_faces_awayFrom]
  change (t.Nonempty ∧ t ⊆ S) ∧ ¬S ⊆ t ↔ t.Nonempty ∧ t ⊂ S
  rw [Finset.ssubset_def, and_assoc]

theorem mem_facets_simplexComplex (S : Finset E) (hS : AffineIndependent ℝ ((↑) : S → E))
    (hne : S.Nonempty) : S ∈ (simplexComplex S hS).facets :=
  mem_facets.2 ⟨⟨hne, subset_rfl⟩, fun _ ht hSt => le_antisymm hSt ht.2⟩

theorem triangle_nonempty : triangle.Nonempty := ⟨!₂[0, 0], by simp [triangle]⟩

/-- The edge from `(0, 0)` to `(1, 0)` of the triangle. -/
noncomputable def baseEdge : Finset (EuclideanSpace ℝ (Fin 2)) := {!₂[0, 0], !₂[1, 0]}

theorem baseEdge_card : baseEdge.card = 2 := Finset.card_pair triangle_ne₁.symm

theorem baseEdge_mem_facets :
    baseEdge ∈ (boundaryComplex triangle triangle_indep).facets := by
  have hsub : baseEdge ⊆ triangle := by
    intro x hx
    simp only [baseEdge, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [triangle]
  have hss : baseEdge ⊂ triangle :=
    Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => by
      have := congrArg Finset.card h
      rw [baseEdge_card, triangle_card] at this
      exact absurd this (by norm_num)⟩
  refine mem_facets.2 ⟨⟨⟨!₂[0, 0], by simp [baseEdge]⟩, hss⟩, fun t ht hbt => ?_⟩
  refine Finset.eq_of_subset_of_card_le hbt ?_
  have := Finset.card_lt_card ht.2
  rw [triangle_card] at this
  rw [baseEdge_card]
  omega

/-- Away from the vertex `(0, 0)`, the boundary of the triangle keeps exactly the faces that
avoid `(0, 0)`. -/
example (G : Finset (EuclideanSpace ℝ (Fin 2))) :
    G ∈ ((boundaryComplex triangle triangle_indep).awayFrom {!₂[0, 0]}).faces ↔
      (G.Nonempty ∧ G ⊂ triangle) ∧ !₂[0, 0] ∉ G := by
  rw [mem_faces_awayFrom, Finset.singleton_subset_iff]
  rfl

/-- Away from the facet `baseEdge`, the boundary of the triangle keeps all other faces. -/
example : ((boundaryComplex triangle triangle_indep).awayFrom baseEdge).faces =
    (boundaryComplex triangle triangle_indep).faces \ {baseEdge} :=
  faces_awayFrom_of_mem_facets baseEdge_mem_facets

example : baseEdge.centroid ℝ id ∈ (boundaryComplex triangle triangle_indep).space :=
  centroid_mem_space (facets_subset baseEdge_mem_facets)

example : baseEdge.centroid ℝ id ∉
    ((boundaryComplex triangle triangle_indep).awayFrom baseEdge).space :=
  centroid_notMem_space_awayFrom (facets_subset baseEdge_mem_facets)

/-- The barycenter of `baseEdge` is its midpoint `(1 / 2, 0)`. -/
theorem baseEdge_centroid : baseEdge.centroid ℝ id = !₂[1 / 2, 0] := by
  rw [← sum_centroidWeightsIndicator_smul ⟨!₂[0, 0], by simp [baseEdge]⟩, baseEdge,
    Finset.sum_pair triangle_ne₁.symm, centroidWeightsIndicator_apply_of_mem (by simp),
    centroidWeightsIndicator_apply_of_mem (by simp), ← baseEdge, baseEdge_card]
  ext i
  fin_cases i <;> simp

/-- The full triangle with its barycenter removed deformation retracts onto its boundary. -/
noncomputable example :
    ContinuousMap.HomotopyEquiv
      ↥((simplexComplex triangle triangle_indep).space \ {triangle.centroid ℝ id})
      ↥((simplexComplex triangle triangle_indep).awayFrom triangle).space :=
  awayFromHomotopyEquiv (simplexComplex_faces_finite _ _) ⟨triangle_nonempty, subset_rfl⟩

example : ((simplexComplex triangle triangle_indep).awayFrom triangle).faces =
    (boundaryComplex triangle triangle_indep).faces :=
  faces_simplexComplex_awayFrom _ _

/-- Removing the midpoint of `baseEdge` from the boundary of the triangle leaves a space
homotopy equivalent to the union of the other two edges. -/
noncomputable example :
    ContinuousMap.HomotopyEquiv
      ↥((boundaryComplex triangle triangle_indep).space \ {baseEdge.centroid ℝ id})
      ↥((boundaryComplex triangle triangle_indep).awayFrom baseEdge).space :=
  awayFromHomotopyEquiv (boundaryComplex_faces_finite _ _) (facets_subset baseEdge_mem_facets)

end MathlibExtTest.SimplicialComplex
