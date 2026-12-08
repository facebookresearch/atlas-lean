/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.LinearArrangement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

namespace SimpleGraph

private def forward (u v : Fin 7) : Prop :=
  (u = 0 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 2 ∨ v = 5 ∨ v = 6))

private instance (u v : Fin 7) : Decidable (forward u v) := by
  unfold forward
  infer_instance

-- Hubs 0 and 1 each have two leaves. Vertex 2 subdivides the edge joining the hubs.
private def tree : SimpleGraph (Fin 7) := SimpleGraph.fromRel forward

private instance : DecidableRel tree.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (forward u v ∨ forward v u)))

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem tree_isTree : tree.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← tree.edgeFinset_card]
  refine ⟨⟨fun u v => ?_⟩, by decide⟩
  have toMiddle (v : Fin 7) : tree.Reachable v 2 := by
    fin_cases v
    · exact (show tree.Adj 0 2 by decide).reachable
    · exact (show tree.Adj 1 2 by decide).reachable
    · exact .refl 2
    · exact (show tree.Adj 3 0 by decide).reachable.trans (show tree.Adj 0 2 by decide).reachable
    · exact (show tree.Adj 4 0 by decide).reachable.trans (show tree.Adj 0 2 by decide).reachable
    · exact (show tree.Adj 5 1 by decide).reachable.trans (show tree.Adj 1 2 by decide).reachable
    · exact (show tree.Adj 6 1 by decide).reachable.trans (show tree.Adj 1 2 by decide).reachable
  exact (toMiddle u).trans (toMiddle v).symm

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem tree_hubs : ∀ v : Fin 7, 3 ≤ tree.degree v ↔ v = 0 ∨ v = 1 := by
  decide

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private def best : Equiv.Perm (Fin 7) where
  toFun := ![0, 6, 3, 4, 5, 1, 2]
  invFun := ![0, 5, 6, 2, 3, 4, 1]
  left_inv := by decide
  right_inv := by decide

private def mixed : Equiv.Perm (Fin 7) := Equiv.swap 1 2

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem best_cost : tree.linearArrangementCost best = 24 := by decide

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem best_middle_level : tree.linearArrangementLevel best 2 = 0 := by decide

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem best_hub_level : tree.linearArrangementLevel best 1 = -3 := by decide

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem cost_from_levels :
    -(∑ v, (best v : ℤ) * tree.linearArrangementLevel best v) = 24 := by
  rw [← tree.linearArrangementCost_eq_neg_sum]
  exact best_cost

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem level_bound_at_hub : (3 : ℤ) ≤ tree.degree 1 := by
  have hb := tree.abs_linearArrangementLevel_le_degree best 1
  rw [best_hub_level] at hb
  exact hb

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem best_middle_thistle : tree.IsThistle best 2 := by
  rw [isThistle_iff]
  decide

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem best_hub_not_thistle : ¬tree.IsThistle best 1 := by
  rw [isThistle_iff]
  decide

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem hub_not_in_bridge : ¬tree.InHubBridge 0 1 0 := by
  rw [inHubBridge_iff]
  exact fun h => h.1 rfl

-- Recompute the objective directly from the six edges when enumerating permutations.
private def edgeCost (positions : List (Fin 7)) : ℤ :=
  match positions with
  | [a, b, c, d, e, f, g] =>
    |(a : ℤ) - c| + |(b : ℤ) - c| + |(a : ℤ) - d| +
      |(a : ℤ) - e| + |(b : ℤ) - f| + |(b : ℤ) - g|
  | _ => 0

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem cost_eq_edgeCost (σ : Equiv.Perm (Fin 7)) :
    tree.linearArrangementCost σ = edgeCost (List.ofFn σ) := by
  have pair (i j : Fin 7) :
      (if σ i < σ j then |(σ i : ℤ) - σ j| else 0) +
      (if σ j < σ i then |(σ j : ℤ) - σ i| else 0) = |(σ i : ℤ) - σ j| := by
    rw [abs_sub_comm (σ j : ℤ)]
    rcases lt_trichotomy (σ i) (σ j) with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, not_lt_of_ge h.le]
  have vertices : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  conv_lhs =>
    simp (config := { decide := true }) [linearArrangementCost, vertices, Finset.sum_insert, tree,
      fromRel_adj, forward]
  change _ = |(σ 0 : ℤ) - σ 2| + |(σ 1 : ℤ) - σ 2| + |(σ 0 : ℤ) - σ 3| +
    |(σ 0 : ℤ) - σ 4| + |(σ 1 : ℤ) - σ 5| + |(σ 1 : ℤ) - σ 6|
  conv_rhs => rw [← pair 0 2, ← pair 1 2, ← pair 0 3, ← pair 0 4, ← pair 1 5, ← pair 1 6]
  abel

private def tails (first : Fin 7) : List (List (Fin 7)) :=
  ((List.finRange 7).erase first).permutations'

private def allTailsBounded (first : Fin 7) : Prop :=
  (tails first).all (fun rest => decide (edgeCost (first :: rest) ≤ 24)) = true

set_option maxHeartbeats 400000 in
-- Bound the kernel decision check on the 720 possible tails.
set_option maxRecDepth 4096 in
private theorem tails_zero : allTailsBounded 0 := by
  unfold allTailsBounded
  decide
set_option maxHeartbeats 400000 in
-- Bound the kernel decision check on the 720 possible tails.
set_option maxRecDepth 4096 in
private theorem tails_one : allTailsBounded 1 := by
  unfold allTailsBounded
  decide
set_option maxHeartbeats 400000 in
-- Bound the kernel decision check on the 720 possible tails.
set_option maxRecDepth 4096 in
private theorem tails_two : allTailsBounded 2 := by
  unfold allTailsBounded
  decide
set_option maxHeartbeats 400000 in
-- Bound the kernel decision check on the 720 possible tails.
set_option maxRecDepth 4096 in
private theorem tails_three : allTailsBounded 3 := by
  unfold allTailsBounded
  decide
set_option maxHeartbeats 400000 in
-- Bound the kernel decision check on the 720 possible tails.
set_option maxRecDepth 4096 in
private theorem tails_four : allTailsBounded 4 := by
  unfold allTailsBounded
  decide
set_option maxHeartbeats 400000 in
-- Bound the kernel decision check on the 720 possible tails.
set_option maxRecDepth 4096 in
private theorem tails_five : allTailsBounded 5 := by
  unfold allTailsBounded
  decide
set_option maxHeartbeats 400000 in
-- Bound the kernel decision check on the 720 possible tails.
set_option maxRecDepth 4096 in
private theorem tails_six : allTailsBounded 6 := by
  unfold allTailsBounded
  decide

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem best_is_maximum :
    ∀ σ : Equiv.Perm (Fin 7), tree.linearArrangementCost σ ≤ tree.linearArrangementCost best := by
  intro σ
  rw [best_cost, cost_eq_edgeCost, List.ofFn_succ]
  have hperm : (List.ofFn σ).Perm (List.finRange 7) := by
    rw [List.ofFn_eq_map]
    exact σ.map_finRange_perm
  have hmem : List.ofFn (fun i => σ i.succ) ∈ tails (σ 0) := by
    rw [tails, List.mem_permutations']
    simpa only [List.ofFn_succ, List.erase_cons_head] using hperm.erase (σ 0)
  have hbound (first : Fin 7) : allTailsBounded first := by
    fin_cases first
    exacts [tails_zero, tails_one, tails_two, tails_three, tails_four, tails_five, tails_six]
  exact of_decide_eq_true (List.all_eq_true.mp (hbound (σ 0)) _ hmem)

set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem best_has_unique_thistle_in_bridge :
    tree.InHubBridge 0 1 2 ∧ ∀ v, tree.IsThistle best v → v = 2 := by
  obtain ⟨unique, inBridge⟩ :=
    tree_isTree.thistles_of_maximum_linearArrangement tree_hubs best best_is_maximum
  exact ⟨inBridge 2 best_middle_thistle, fun v hv => unique v 2 hv best_middle_thistle⟩

-- Vertices 1 and 2 are distinct thistles of this arrangement. Uniqueness rules out maximality.
set_option maxHeartbeats 400000 in
-- Give this regression check a finite elaboration budget.
private theorem two_thistles_rule_out_maximality :
    ¬(∀ σ : Equiv.Perm (Fin 7), tree.linearArrangementCost σ ≤ tree.linearArrangementCost mixed) := by
  intro hmax
  have h1 : tree.IsThistle mixed 1 := by
    rw [isThistle_iff]
    decide
  have h2 : tree.IsThistle mixed 2 := by
    rw [isThistle_iff]
    decide
  have unique := (tree_isTree.thistles_of_maximum_linearArrangement tree_hubs mixed hmax).1
  exact (show (1 : Fin 7) ≠ 2 by decide) (unique 1 2 h1 h2)

end SimpleGraph
