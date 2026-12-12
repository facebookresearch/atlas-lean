/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.DoubleCoverIncidenceExpansion

/-! # Triangle double-cover incidence checks -/

namespace MathlibExtTest.Combinatorics.SpectralExpander

open MathlibExt.Combinatorics.SpectralExpander
open Finset Matrix

private abbrev K := (⊤ : SimpleGraph (Fin 3))

-- On the zero-sum subspace, the triangle adjacency operator is exactly -I. Thus d = 2
-- and the normalized absolute spectral parameter is 1/2, not the unnormalized value 1.
private theorem triangle_spectral : IsSpectralExpander K 2 (1 / 2) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro v
    rw [← K.card_neighborFinset_eq_degree]
    simp [SimpleGraph.neighborFinset_top, card_compl]
  · intro x hx
    have he : K.adjMatrix ℝ *ᵥ x = -x := by
      funext v
      rw [K.adjMatrix_mulVec_apply]
      have hs : K.neighborFinset v = univ.erase v := by ext w; simp [eq_comm]
      rw [hs]
      have h := Finset.sum_erase_add univ x (mem_univ v)
      rw [hx] at h
      exact eq_neg_of_add_eq_zero_left h
    rw [he, neg_dotProduct, dotProduct_neg]
    norm_num

-- At β=3/2 a single edge is below the threshold, and its two tagged neighbors exceed 4/3.
example : let S : Finset (Fin 3 × Fin 3) := {(0, 1)}
    (4 / 3 : ℝ) ≤ (coverEndpoints S).card := by
  intro S
  have hs : S ⊆ K.interedges univ univ := by
    simp [S, K, SimpleGraph.mem_interedges_iff, SimpleGraph.top_adj]
  have h := coverEndpoints_expansion K triangle_spectral (β := 3 / 2) (by norm_num) (by norm_num)
    S hs (by norm_num [S])
  norm_num [S] at h ⊢
  linarith

-- When β equals the unnormalized parameter the size condition only allows the empty set.
example {S : Finset (Fin 3 × Fin 3)} (hs : S ⊆ K.interedges univ univ)
    (hsize : (S.card : ℝ) ≤ (1 : ℝ) * (1 - 2 * (1 / 2)) * Fintype.card (Fin 3) / 2) :
    2 * (S.card : ℝ) ≤ (coverEndpoints S).card := by
  simpa using coverEndpoints_expansion K triangle_spectral (β := 1) (by norm_num) (by norm_num)
    S hs hsize

-- The two orientations of one base edge yield four tagged endpoints, although only two
-- distinct untagged vertices occur.
example : (coverEndpoints ({(0,1), (1,0)} : Finset (Fin 3 × Fin 3))).card = 4 := by
  decide

end MathlibExtTest.Combinatorics.SpectralExpander
