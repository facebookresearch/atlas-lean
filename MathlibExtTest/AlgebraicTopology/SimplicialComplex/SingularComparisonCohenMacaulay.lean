/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialComplex.SingularComparisonCohenMacaulay

/-!
# Tests for the Cohen–Macaulay property of simplicial spheres

The main theorem and its unfolded form on an abstract finite simplicial sphere, the case of
the empty face, and the purity of simplicial spheres.
-/

-- These fixtures and checks are private to the test module.
set_option linter.privateModule false

open Finset CategoryTheory Limits MathlibExt.Combinatorics.RationalSimplicialHomologyShared
  MathlibExt.Combinatorics.SimplicialSphereShared MathlibExt.Combinatorics.VertexScheme
  MathlibExt.Combinatorics.CohenMacaulayPartitionabilityAMR156Problem0005Wanted
  MathlibExt.AlgebraicTopology.SimplicialComplex _root_.AlgebraicTopology

namespace MathlibExtTest.AlgebraicTopology.SimplicialComplex.SingularComparisonCohenMacaulay

-- A finite simplicial sphere has a Cohen–Macaulay vertex scheme.
example {d : ℕ} (X : FiniteSimplicialSphere d) :
    IsCohenMacaulayOverRat (vertexScheme X.K) :=
  isCohenMacaulayOverRat_vertexScheme X

-- Unfolded: every link has vanishing reduced Betti numbers below its top cardinality.
example {d : ℕ} (X : FiniteSimplicialSphere d)
    {F : Finset ℕ} (hF : F ∈ vertexScheme X.K) {k : ℕ}
    (hk : k < topCard (link (vertexScheme X.K) F)) :
    reducedBetti (link (vertexScheme X.K) F) k = 0 :=
  isCohenMacaulayOverRat_vertexScheme X F hF k hk

-- In particular the whole vertex scheme (the link of the empty face) is acyclic below the top.
example {d : ℕ} (X : FiniteSimplicialSphere d) {k : ℕ}
    (hk : k < topCard (vertexScheme X.K)) : reducedBetti (vertexScheme X.K) k = 0 := by
  have h := isCohenMacaulayOverRat_vertexScheme X ∅ empty_mem_vertexScheme k
  rw [link_empty] at h
  exact h hk

-- The facets of a finite simplicial `(d-1)`-sphere have `d` vertices.
example {d : ℕ} (X : FiniteSimplicialSphere d) {σ : Finset (EuclideanSpace ℝ (Fin d))}
    (hσ : σ ∈ X.K.facets) : σ.card = d :=
  card_eq_of_mem_facets X hσ

-- The empty sphere `S⁻¹` has no facets.
example (X : FiniteSimplicialSphere 0) : X.K.facets = ∅ := by
  ext σ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hσ
  have h := card_eq_of_mem_facets X hσ
  exact (X.K.nonempty_of_mem_faces (Geometry.SimplicialComplex.facets_subset hσ)).ne_empty
    (card_eq_zero.1 h)

end MathlibExtTest.AlgebraicTopology.SimplicialComplex.SingularComparisonCohenMacaulay
