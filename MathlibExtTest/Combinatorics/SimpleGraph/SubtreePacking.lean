/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.SubtreePacking
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.NormNum

/-! A branching tree with three arms, repeated input, and a counterexample off trees. -/

namespace SimpleGraph.SubtreePacking.Tests

open Finset

-- Each arm contributes a center-to-leaf edge (false) and a singleton leaf (true).
-- No linear ordering of the four vertices makes all three edges intervals.
private abbrev Idx := Bool × Fin 3
private abbrev T := starGraph (0 : Fin 4)
private def A (i : Idx) : Set (Fin 4) := if i.1 then {i.2.succ} else {0,i.2.succ}
private def top (i : Idx) : Fin 4 := if i.1 then i.2.succ else 0
private def depth (i : Idx) : ℕ := if i.1 then 1 else 0
private def contains (i : Idx) (v : Fin 4) : Bool :=
  if i.1 then decide (v = i.2.succ) else decide (v = 0 ∨ v = i.2.succ)
private def input : List Idx :=
  [(true,1),(false,1),(false,0),(true,0),(true,2),(true,1),(false,2)]
private abbrev chosen := (greedy top depth contains input).toFinset

private theorem chosen_eq : chosen = {(true,0),(true,1),(true,2)} := by
  let cmp (i j : Idx) := decide (depth i ≤ depth j)
  let a : List Idx := [(true,1),(false,1)]
  let b : List Idx := [(false,0),(true,0)]
  let c : List Idx := [(true,2),(true,1)]
  let d : List Idx := [(false,2)]
  change (scan top contains (((a ++ b) ++ (c ++ d)).mergeSort cmp)).toFinset = _
  rw [List.mergeSort_append (a ++ b) (c ++ d) (by decide) (by decide),
    List.mergeSort_append a b (by decide) (by decide),
    List.mergeSort_append c d (by decide) (by decide)]
  norm_num [a, b, c, d, List.mergeSort_pair, List.cons_merge_cons, cmp, depth, scan, contains, top]
  decide

example : chosen.card = 3 ∧ chosen.image top = {1,2,3} := by rw [chosen_eq]; decide

-- Prove extremality against *all* competitors, not just the numeric output.
example : (∀ Q ⊆ input.toFinset, (Q : Set Idx).PairwiseDisjoint A → Q.card ≤ 3) ∧
    ∀ H : Finset (Fin 4), Pierces A input.toFinset H → 3 ≤ H.card := by
  have correct (i : Idx) (x) : contains i x = true ↔ x ∈ A i := by
    rcases i with ⟨b,j⟩; cases b <;> simp [contains,A]
  have conn (i : Idx) : (T.induce (A i)).Connected := by
    rcases i with ⟨b,j⟩; cases b
    · exact induce_pair_connected_of_adj (starGraph_center_adj (Fin.succ_ne_zero j).symm)
    · change (T.induce {j.succ}).Connected; exact Connected.of_subsingleton
  have nearest (i : Idx) : IsTop T 0 (A i) (top i) := by
    rcases i with ⟨b,j⟩; cases b <;> simp [IsTop,A,top]
  have levels (i : Idx) : depth i = T.dist 0 (top i) := by
    rcases i with ⟨b,j⟩; cases b <;>
      simp [top,depth,T.dist_eq_one_iff_adj.mpr (starGraph_center_adj (Fin.succ_ne_zero j).symm)]
  obtain ⟨sub,d,hit,equal⟩ := greedy_certificates (isTree_starGraph (0 : Fin 4)) 0 A top depth
    contains input (fun i _ => correct i) (fun i _ => conn i)
    (fun i _ => nearest i) (fun i _ => levels i)
  have card : chosen.card = 3 := by rw [chosen_eq]; decide
  exact ⟨fun _ s p => (card_le_of_packing_piercing s p hit).trans_eq (equal.trans card),
    fun _ h => card ▸ card_le_of_packing_piercing sub d h⟩

-- If all arms meet at the center the optimum is one: a tie may change *which* arm
-- is packed, while the same vertex pierces them all.
example : scan top contains [(false,0),(false,1),(false,2)] = [(false,2)] ∧
    scan top contains [(false,2),(false,1),(false,0)] = [(false,0)] ∧
    scan top contains [] = [] := by decide

-- The scanner does not validate its order. Processing the center before the leaf can
-- select intersecting subtrees even with correct tops and membership tests.
example : scan top contains [(true,0),(false,0)] = [(true,0),(false,0)] ∧
    contains (false,0) (top (true,0)) = true := by decide

-- The empty family needs no piercing vertex, even on a nonempty branching tree.
example : IsLeast {n : ℕ | ∃ H : Finset (Fin 4), Pierces A ∅ H ∧ H.card = n} 0 :=
  ⟨⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩, fun _ _ => Nat.zero_le _⟩

-- The three edges of a triangle pairwise meet, but no single vertex pierces all three.
private def tri (i : Fin 3) : Set (Fin 3) := {i,i + 1}

example : (∀ i j : Fin 3, (tri i ∩ tri j).Nonempty) ∧
    (¬ ∃ x : Fin 3, ∀ i, x ∈ tri i) ∧
    ∀ i, ((⊤ : SimpleGraph (Fin 3)).induce (tri i)).Connected := by
  have rel : ∀ i j : Fin 3, ∃ x : Fin 3, (x = i ∨ x = i + 1) ∧ (x = j ∨ x = j + 1) := by decide
  have notAll : ¬ ∃ x : Fin 3, ∀ i, x = i ∨ x = i + 1 := by decide
  refine ⟨rel, notAll, fun i => induce_pair_connected_of_adj ?_⟩
  exact (by decide : ∀ i : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i (i + 1)) i

end SimpleGraph.SubtreePacking.Tests
