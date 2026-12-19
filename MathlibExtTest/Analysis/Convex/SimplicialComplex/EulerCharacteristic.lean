/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Analysis.Convex.SimplicialComplex.Barycentric
public import MathlibExt.Analysis.Convex.SimplicialComplex.EulerCharacteristic

/-!
# Tests for the Euler characteristic of finite simplicial complexes

The Euler–Poincaré formula gives Euler characteristic `1` for the full triangle and `0` for its
boundary, with coefficients in `ℤ/2`.
-/

@[expose] public section

namespace MathlibExtTest.SimplicialComplex

open Geometry Geometry.SimplicialComplex AlgebraicTopology

variable {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The faces of the full simplex on `S` are the nonempty subsets of `S`. -/
theorem toFinset_simplexComplex (S : Finset E) (hS : AffineIndependent ℝ ((↑) : S → E)) :
    (simplexComplex_faces_finite S hS).toFinset = S.powerset.erase ∅ := by
  ext t
  simp [simplexComplex, Finset.nonempty_iff_ne_empty]

/-- The faces of the boundary of the simplex on `S` are the nonempty proper subsets of `S`. -/
theorem toFinset_boundaryComplex (S : Finset E) (hS : AffineIndependent ℝ ((↑) : S → E)) :
    (boundaryComplex_faces_finite S hS).toFinset = (S.powerset.erase ∅).erase S := by
  ext t
  simp only [Set.Finite.mem_toFinset, Finset.mem_erase, Finset.mem_powerset]
  change t.Nonempty ∧ t ⊂ S ↔ _
  rw [Finset.nonempty_iff_ne_empty, Finset.ssubset_iff_subset_ne]
  tauto

omit [DecidableEq E] in
/-- For nonempty `S`, the alternating count of the faces of the full simplex on `S` is `-1`. -/
theorem sum_toFinset_simplexComplex (S : Finset E) (hS : AffineIndependent ℝ ((↑) : S → E))
    (hne : S.Nonempty) :
    ∑ t ∈ (simplexComplex_faces_finite S hS).toFinset, (-1 : ℤ) ^ t.card = -1 := by
  classical
  have h := Finset.sum_erase_add S.powerset (fun t => (-1 : ℤ) ^ t.card)
    (Finset.empty_mem_powerset S)
  rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, Finset.card_empty, pow_zero] at h
  rw [toFinset_simplexComplex]
  linarith

omit [DecidableEq E] in
/-- For nonempty `S`, the alternating count of the faces of the boundary of the simplex on `S`
is `-1 - (-1) ^ #S`. -/
theorem sum_toFinset_boundaryComplex (S : Finset E) (hS : AffineIndependent ℝ ((↑) : S → E))
    (hne : S.Nonempty) :
    ∑ t ∈ (boundaryComplex_faces_finite S hS).toFinset, (-1 : ℤ) ^ t.card =
      -1 - (-1) ^ S.card := by
  classical
  have h := Finset.sum_erase_add (S.powerset.erase ∅) (fun t => (-1 : ℤ) ^ t.card)
    (Finset.mem_erase.2 ⟨hne.ne_empty, Finset.mem_powerset_self S⟩)
  have h2 := sum_toFinset_simplexComplex S hS hne
  rw [toFinset_simplexComplex] at h2
  rw [toFinset_boundaryComplex]
  linarith

end MathlibExtTest.SimplicialComplex

namespace MathlibExtTest.SimplicialComplex

open Geometry Geometry.SimplicialComplex AlgebraicTopology

/-- The full triangle has mod-two Euler characteristic `1`. -/
example : singularEulerChar (AddCommGrpCat.of (ZMod 2))
    (TopCat.of (simplexComplex triangle triangle_indep).space) = 1 := by
  classical
  rw [(zmodTwo_singularEulerChar_space (simplexComplex_faces_finite _ _)).2,
    sum_toFinset_simplexComplex _ _ ⟨!₂[0, 0], by simp [triangle]⟩]
  norm_num

/-- The boundary of the triangle has mod-two Euler characteristic `0`. -/
example : singularEulerChar (AddCommGrpCat.of (ZMod 2))
    (TopCat.of (boundaryComplex triangle triangle_indep).space) = 0 := by
  classical
  rw [(zmodTwo_singularEulerChar_space (boundaryComplex_faces_finite _ _)).2,
    sum_toFinset_boundaryComplex _ _ ⟨!₂[0, 0], by simp [triangle]⟩, triangle_card]
  norm_num

example : HasFiniteSingularHomology (AddCommGrpCat.of (ZMod 2))
    (TopCat.of (boundaryComplex triangle triangle_indep).space) :=
  (zmodTwo_singularEulerChar_space (boundaryComplex_faces_finite _ _)).1

/-- Every vertex of the boundary of the triangle lies in a facet. -/
example : ∃ σ ∈ (boundaryComplex triangle triangle_indep).facets,
    ({!₂[1, 0]} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ σ :=
  exists_mem_facets_superset (boundaryComplex_faces_finite _ _) singleton_mem_boundaryComplex
end MathlibExtTest.SimplicialComplex
