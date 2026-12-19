/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ChromaticTreeSubset
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

namespace ChromaticTreeSubsetTest
open SimpleGraph SimpleGraph.ChromaticTreeSubset

-- Example 2.3: in the four-vertex star, choose its center and two of its three leaves.
private abbrev star := starGraph (0 : Fin 4)
example : degreeCoeff star 3 1 2 = 3 ∧ degreeCoeff star 3 3 0 = 1 := by decide +kernel
example : degreeCoeff star 1 3 0 = 1 ∧ degreeCoeff star 1 1 0 = 3 := by decide +kernel
example : subsetCount star 0 0 3 = 1 ∧ subsetCount star 4 3 0 = 1 := by decide +kernel
example : decode (chromaticProfileCount star) 4 3 2 0 = 3 := by
  change decode (chromaticProfileCount star) (Fintype.card (Fin 4)) 3 2 0 = 3
  rw [decode_eq star (isTree_starGraph 0).isAcyclic]
  exact_mod_cast (by decide +kernel : subsetCount star 3 2 0 = 3)

-- Two palettes of two colors each, on the coefficient table of a single vertex. To put
-- that vertex in the first palette there are exactly two choices, not four.
example : sample (fun k m => if (∑ i : Fin k, m i) = 1 then 1 else 0) 1 1 1 1 = 2 := by
  decide +kernel

-- These two trees have the same multiset of degrees, but different numbers of adjacent
-- pairs with three boundary edges: arm lengths (3,1,1) versus (2,2,1) at vertex 0.
private def tree (a : Fin 6) : SimpleGraph (Fin 6) := fromEdgeSet
  (↑({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(a, 5)} : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6)))
private instance (a : Fin 6) : DecidableRel (tree a).Adj := by unfold tree; infer_instance
private theorem ac (a : Fin 6) (h : a = 4 ∨ a = 2) : (tree a).IsAcyclic := by
  apply IsTree.isAcyclic; apply isTree_iff_connected_and_card.mpr
  rcases h with rfl | rfl <;> constructor
  · decide +kernel
  · rw [Nat.card_eq_fintype_card, Nat.card_fin]; decide +kernel
  · decide +kernel
  · rw [Nat.card_eq_fintype_card, Nat.card_fin]; decide +kernel
example : ∀ d : Fin 6, (Finset.univ.filter (fun v => (tree 4).degree v = d.val)).card =
    (Finset.univ.filter (fun v => (tree 2).degree v = d.val)).card := by decide +kernel
example : degreeCoeff (tree 4) 2 3 1 = 1 ∧ degreeCoeff (tree 2) 2 3 1 = 2 := by decide +kernel
example : ¬SameChromaticSymmetricFunction (tree 4) (tree 2) := by
  intro same
  have eq := degreeCoeff_eq (ac 4 (Or.inl rfl)) (ac 2 (Or.inr rfl)) same 2 3 1
  have no : degreeCoeff (tree 4) 2 3 1 ≠ degreeCoeff (tree 2) 2 3 1 := by decide +kernel
  exact no eq

end ChromaticTreeSubsetTest
