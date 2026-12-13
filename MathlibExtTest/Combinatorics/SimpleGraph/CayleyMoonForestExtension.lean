/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CayleyMoonForestExtension
import Mathlib.Combinatorics.SimpleGraph.Star

namespace CayleyMoonTest

open SimpleGraph CayleyMoon Finset

-- Two edges in K₄: the endpoint choices give three or four trees, not the
-- same number merely because the prescription has two edges in both cases.
private abbrev meet : List (Fin 4 × Fin 4) := [(0, 1), (1, 2)]
private abbrev apart : List (Fin 4 × Fin 4) := [(0, 1), (2, 3)]
private abbrev pathBlocks : Finset (Finset (Fin 4)) := {{0, 1, 2}, {3}}
private abbrev pairBlocks : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
example : count (prescription meet) = 3 := by
  rw [count_of_scan (show scan meet = some pathBlocks by decide +kernel)]; decide +kernel
example : count (prescription apart) = 4 := by
  rw [count_of_scan (show scan apart = some pairBlocks by decide +kernel)]; decide +kernel
example : count (prescription ((1, 2) :: apart)) = 1 := by
  rw [count_of_scan (show scan ((1, 2) :: apart) = some {univ} by decide +kernel)]; decide +kernel

-- With two components this also checks the natural-exponent boundary in the
-- conditional count: every one of four possible extra edges has one completion.
example : count (prescription ((1, 2) :: apart)) * 4 = count (prescription apart) := by
  rw [count_of_scan (show scan ((1, 2) :: apart) = some {univ} by decide +kernel),
    count_of_scan (show scan apart = some pairBlocks by decide +kernel)]; decide +kernel

-- The two pairs have only one quotient-tree shape. Its four possible choices
-- of a lifted edge are in bijection with *all* four original spanning trees.
example : Nat.card (Choices (prescription apart) ⊤) = 4 := by
  classical
  let F := prescription apart
  obtain ⟨ac, eq⟩ := scan_spec (show scan apart = some pairBlocks by decide +kernel)
  have two : Nat.card F.ConnectedComponent = 2 := by
    rw [← card_blocks]; change (blocks (prescription apart)).card = 2; rw [eq]; decide +kernel
  let _ := Fintype.ofFinite F.ConnectedComponent
  have tiny : ENat.card F.ConnectedComponent ≤ 2 := by
    rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, two]; rfl
  have qt : (⊤ : SimpleGraph F.ConnectedComponent).IsTree :=
    ⟨connected_top, IsAcyclic.of_card_le_two tiny⟩
  have only (t : Extension F) : quotientTree F t.val = ⊤ := by
    apply top_unique
    exact (isTree_iff_maximal_isAcyclic.mp (quotient_spec t.prop.1 t.prop.2).1).2.2 qt.2 le_top
  let all : Shape F ⊤ ≃ Extension F := Equiv.subtypeUnivEquiv only
  rw [Nat.card_congr ((liftEquiv ac _ qt).trans all)]
  change count (prescription apart) = 4
  rw [count_of_scan (show scan apart = some pairBlocks by decide +kernel)]; decide +kernel

-- Two different trees on the same four labels leave the same two other
-- labels isolated. Both have 4·1·1·6 = 24 labeled spanning-tree extensions.
private abbrev path : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3)]
private abbrev fork : List (Fin 6 × Fin 6) := [(0, 1), (0, 2), (0, 3)]
private abbrev sizes : Finset (Finset (Fin 6)) := {{0, 1, 2, 3}, {4}, {5}}
example : count (prescription path) = 24 ∧ count (prescription fork) = 24 := by
  rw [count_of_scan (show scan path = some sizes by decide +kernel),
    count_of_scan (show scan fork = some sizes by decide +kernel)]; decide +kernel

-- Distinguish redundant raw input from a genuine cycle in the simple graph.
example : scan ((1, 0) :: apart) = none ∧ scan ((2, 0) :: meet) = none := by decide +kernel
example : prescription ((1, 0) :: apart) = prescription apart := by
  change prescription apart ⊔ edge 1 0 = prescription apart
  rw [edge_comm, sup_eq_left]; exact le_sup_right
example : count (prescription ((2, 0) :: meet)) = 0 := by
  apply count_of_cycle; intro ac
  have reach : (prescription meet).Reachable 2 0 :=
    (show (prescription meet).Adj 2 1 by simp [prescription, edge_adj]).reachable.trans
      (show (prescription meet).Adj 1 0 by simp [prescription, edge_adj]).reachable
  have choice := (isAcyclic_sup_fromEdgeSet_iff.mp ac).2 reach
  exact choice.elim (by decide) (by simp [prescription, edge_adj])

-- Empty edge prescription (Cayley), already a tree, and no vertices.
example : count (prescription ([] : List (Fin 4 × Fin 4))) = 16 := by
  rw [count_of_scan (es := []) (P := {{0}, {1}, {2}, {3}}) (by decide +kernel)]; decide +kernel
example : count (prescription ([] : List (Fin 1 × Fin 1))) = 1 := by
  rw [count_of_scan (es := []) (P := {{0}}) (by decide +kernel)]; decide +kernel
example : count (prescription ([] : List (Fin 0 × Fin 0))) = 0 := by
  rw [count_of_scan (es := []) (P := ∅) (by decide +kernel)]; decide +kernel

-- On infinitely many labels there is one distinct star-shaped extension per center.
-- The natural cardinality is zero even though there are infinitely many extensions.
example : Infinite (Extension (⊥ : SimpleGraph ℕ)) ∧ count (⊥ : SimpleGraph ℕ) = 0 := by
  let star (r : ℕ) : Extension (⊥ : SimpleGraph ℕ) := ⟨starGraph r, bot_le, isTree_starGraph r⟩
  have inj : Function.Injective star := by
    intro a b eq
    by_contra ne
    let c := a + b + 1
    have ac : a ≠ c := by dsimp [c]; omega
    have cb : c ≠ b := by dsimp [c]; omega
    have graphs : starGraph a = starGraph b := congrArg Subtype.val eq
    have ed : (starGraph a).Adj a c := starGraph_adj.mpr ⟨ac, Or.inl rfl⟩
    rw [graphs] at ed
    exact (starGraph_adj.mp ed).2.elim ne cb
  let _ : Infinite (Extension (⊥ : SimpleGraph ℕ)) := Infinite.of_injective star inj
  exact ⟨inferInstance, Nat.card_eq_zero_of_infinite⟩

end CayleyMoonTest
