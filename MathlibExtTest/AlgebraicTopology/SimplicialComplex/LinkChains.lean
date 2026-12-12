/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialComplex.LinkChains
import MathlibExt.AlgebraicTopology.SimplicialComplex.SingularComparisonChains

/-!
# Tests for link chains

On the boundary of the triangle with vertices `0, 1, 2`, the link of `0` is two points. The
link chain isomorphism then gives the relative Betti numbers of the pair (boundary, faces not
containing `0`) and the reduced Betti numbers of the closed star of `0`, both shifted by one.
-/

-- These fixtures and checks are private to the test module.
set_option linter.privateModule false

open Finset MathlibExt.Combinatorics.RationalSimplicialHomologyShared
  MathlibExt.AlgebraicTopology.SimplicialComplex

namespace MathlibExtTest.AlgebraicTopology.SimplicialComplex.LinkChains

/-- The boundary of the triangle on the vertices `0, 1, 2`, with the empty face. -/
private def triangleBoundary : Finset (Finset ℕ) :=
  {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}

private lemma isSimplicialComplex_triangleBoundary : IsSimplicialComplex triangleBoundary := by
  have h : ∀ σ ∈ triangleBoundary, ∀ τ ∈ σ.powerset, τ ∈ triangleBoundary := by decide
  exact fun σ hσ τ hτ => h σ hσ τ (mem_powerset.2 hτ)

/-- The link of the vertex `0`: the empty face and the two opposite vertices. -/
private lemma link_triangleBoundary : link triangleBoundary {0} = {∅, {1}, {2}} := by
  decide

-- The relative Betti number of `(K, K₀)` is the reduced Betti number of `K \ K₀`.
example (K K₀ : Finset (Finset ℕ)) (k : ℕ) : relativeBetti K K₀ k = reducedBetti (K \ K₀) k :=
  rfl

/-- Two points: the reduced Betti number in index `1` (that is, `dim H̃₀`) is `1`. -/
private lemma reducedBetti_twoPoints_one :
    reducedBetti ({∅, {1}, {2}} : Finset (Finset ℕ)) 1 = 1 := by
  have h2 : facesOfCard ({∅, {1}, {2}} : Finset (Finset ℕ)) (1 + 1) = ∅ := by decide
  have hr1 : (boundaryMatrix ({∅, {1}, {2}} : Finset (Finset ℕ)) 1).rank = 0 := by
    have : IsEmpty (facesOfCard ({∅, {1}, {2}} : Finset (Finset ℕ)) (1 + 1)) := by
      rw [h2]; infer_instance
    exact le_antisymm ((Matrix.rank_le_card_width _).trans (le_of_eq Fintype.card_eq_zero))
      (Nat.zero_le _)
  have hr0 := rank_boundaryMatrix_zero_eq_one (S := ({∅, {1}, {2}} : Finset (Finset ℕ)))
    (by decide) (v := 1) (by decide)
  have hc : (facesOfCard ({∅, {1}, {2}} : Finset (Finset ℕ)) 1).card = 2 := by decide
  rw [reducedBetti, ite_eq_right (by omega), show 1 - 1 = 0 from rfl, hr0, hr1, hc]
  norm_num

/-- Two points: the reduced Betti number in index `0` (that is, `dim H̃₋₁`) is `0`. -/
private lemma reducedBetti_twoPoints_zero :
    reducedBetti ({∅, {1}, {2}} : Finset (Finset ℕ)) 0 = 0 := by
  have hr0 := rank_boundaryMatrix_zero_eq_one (S := ({∅, {1}, {2}} : Finset (Finset ℕ)))
    (by decide) (v := 1) (by decide)
  have hc : (facesOfCard ({∅, {1}, {2}} : Finset (Finset ℕ)) 0).card = 1 := by decide
  rw [reducedBetti, ite_eq_left rfl, hr0, hc]
  norm_num

-- The link chain isomorphism on the triangle boundary: the pair (boundary, faces missing `0`)
-- has relative Betti number `1` in index `2`, the reduced Betti number of the link in index `1`.
example : relativeBetti triangleBoundary (triangleBoundary.filter fun G => ¬ {0} ⊆ G) (1 + 1) =
    1 := by
  have h := relativeBetti_closedStarComplement isSimplicialComplex_triangleBoundary {0} 1
  rw [card_singleton, link_triangleBoundary, reducedBetti_twoPoints_one] at h
  exact h

example : relativeBetti triangleBoundary (triangleBoundary.filter fun G => ¬ {0} ⊆ G) (0 + 1) =
    0 := by
  have h := relativeBetti_closedStarComplement isSimplicialComplex_triangleBoundary {0} 0
  rw [card_singleton, link_triangleBoundary, reducedBetti_twoPoints_zero] at h
  exact h

-- The closed star of `0` has the reduced Betti numbers of the link, shifted by one.
example : reducedBetti (triangleBoundary.filter ({0} ⊆ ·)) (1 + 1) = 1 := by
  have h := reducedBetti_star isSimplicialComplex_triangleBoundary {0} 1
  rw [card_singleton, link_triangleBoundary, reducedBetti_twoPoints_one] at h
  exact h

-- The bijection between the faces containing `0` and the faces of its link removes `0`.
example : ((starLinkEquiv isSimplicialComplex_triangleBoundary {0} (n := 2) (k := 1) (by simp)
    ⟨{0, 1}, by decide⟩ : facesOfCard (link triangleBoundary {0}) 1) : Finset ℕ) = {1} := by
  rw [starLinkEquiv_apply_coe]
  decide

-- The sign `linkSign F G` is `(-1)` to the number of pairs `f ∈ F`, `h ∈ G \ F` with `f < h`.
example : linkSign ({0} : Finset ℕ) {0, 1} = -1 := by
  have h : ∑ h ∈ ({0, 1} : Finset ℕ) \ {0}, (({0} : Finset ℕ).filter (· < h)).card = 1 := by
    decide
  rw [linkSign, h]
  norm_num

example : linkSign ({1} : Finset ℕ) {0, 1} = 1 := by
  have h : ∑ h ∈ ({0, 1} : Finset ℕ) \ {1}, (({1} : Finset ℕ).filter (· < h)).card = 0 := by
    decide
  rw [linkSign, h]
  norm_num

end MathlibExtTest.AlgebraicTopology.SimplicialComplex.LinkChains
