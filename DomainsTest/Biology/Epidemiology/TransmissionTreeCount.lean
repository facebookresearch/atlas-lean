/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TransmissionTreeCount
import Domains.Biology.PopulationGenetics.Coalescent.LodgepoleHistories

/-!
# Tests for counting transmission trees compatible with a phylogeny

Adjacency in `addrGraph`; the node and tip sets of small trees and of their planted versions; an
explicit admissible partition of the two-tip tree and two partitions that are not admissible, one
failing the tip condition and one failing connectivity; the values (`.ret`) and costs (`.time`) of
`postorderCounts` on the two-tip tree, the three-tip tree, the balanced four-tip tree and the
caterpillar with ten tips, with the counts they give through `ret_postorderCounts` (`2` and `3`, `5`
and `8`, `12` and `21`, `4181`, matching Hall and Colijn's five transmission trees on a three-tip
phylogeny and eight partitions of its unrooted version); Propositions 1 and 2 on the two-tip tree;
and `IsCaterpillar` on these trees.
-/

namespace DomainsTest.Biology.Epidemiology.TransmissionTrees

open Finset MathlibExt.Biology.PopulationGenetics.CoalescentHistories
open Domains.Biology.Epidemiology.TransmissionTrees

-- The tree with two tips.
abbrev ttCherry : BinaryTree Unit := .node () .nil .nil

-- The tree with three tips.
abbrev ttThreeTips : BinaryTree Unit := .node () ttCherry .nil

-- The balanced tree with four tips.
abbrev ttBalancedFour : BinaryTree Unit := .node () ttCherry ttCherry

-- `caterpillar k`, from the coalescent histories, has `k + 1` tips (`numLeaves_caterpillar`), and
-- each of its internal nodes has a tip as its right child.
private theorem tt_isCaterpillar_caterpillar : ∀ k, IsCaterpillar (caterpillar k)
  | 0 => trivial
  | k + 1 => Or.inr ⟨rfl, tt_isCaterpillar_caterpillar k⟩

/-! ### Nodes and tips -/

example : addrGraph.Adj [false] [false, true] := addrGraph_adj.2 (Or.inl ⟨true, rfl⟩)

example : addrGraph.Adj [true, false] [true] := addrGraph_adj.2 (Or.inr ⟨false, rfl⟩)

example : ¬ addrGraph.Adj [] [false, true] := by simp [addrGraph_adj]

example : ¬ addrGraph.Adj [false] [true] := by simp [addrGraph_adj]

example : nodeAddrs ttCherry = {[], [false], [true]} := by decide

example : leafAddrs ttCherry = {[false], [true]} := by decide

example : plantedNodes .nil = {[], [false]} := by decide

example : plantedTips .nil = {[], [false]} := by decide

example : plantedNodes ttCherry = {[], [false], [false, false], [false, true]} := by decide

example : plantedTips ttCherry = {[], [false, false], [false, true]} := by decide

example : leafAddrs ttThreeTips = {[false, false], [false, true], [true]} := by decide

/-! ### Admissible and non-admissible partitions -/

private theorem ttConnected_singleton (v : List Bool) :
    (addrGraph.induce ({v} : Set (List Bool))).Connected := by
  have : Nonempty ({v} : Set (List Bool)) := ⟨⟨v, rfl⟩⟩
  exact ⟨fun x y => by rw [Subsingleton.elim x y]⟩

-- The partition `{{root, left tip}, {right tip}}` of the two-tip tree.
def ttCherryPartition : Finpartition (nodeAddrs ttCherry) where
  parts := {{[], [false]}, {[true]}}
  supIndep := by
    rw [Finset.supIndep_pair (by decide)]
    decide
  sup_parts := by decide
  bot_notMem := by decide

/-- The root joined to the left tip, with the right tip alone, is admissible. -/
example : ttCherryPartition ∈ admissiblePartitions (nodeAddrs ttCherry) (leafAddrs ttCherry) := by
  rw [mem_admissiblePartitions]
  intro s hs
  simp only [ttCherryPartition, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · refine ⟨by decide, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact SimpleGraph.induce_pair_connected_of_adj (addrGraph_adj.2 (Or.inl ⟨false, rfl⟩))
  · refine ⟨by decide, ?_⟩
    rw [Finset.coe_singleton]
    exact ttConnected_singleton _

-- The partition of the two-tip tree with a single part, which holds both tips.
def ttCherryOnePart : Finpartition (nodeAddrs ttCherry) where
  parts := {{[], [false], [true]}}
  supIndep := Finset.supIndep_singleton _ _
  sup_parts := by decide
  bot_notMem := by decide

/-- A part with two tips is not allowed. -/
example : ttCherryOnePart ∉ admissiblePartitions (nodeAddrs ttCherry) (leafAddrs ttCherry) := by
  rw [mem_admissiblePartitions]
  intro h
  have := (h {[], [false], [true]} (by simp [ttCherryOnePart])).1
  revert this
  decide

-- A partition of the three-tip tree whose parts each hold one tip, but whose part
-- `{root, leftmost tip}` is not connected.
def ttThreeTipsDisconnected : Finpartition (nodeAddrs ttThreeTips) where
  parts := {{[], [false, false]}, {[false], [false, true]}, {[true]}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Connectivity is not automatic: each part holds one tip, yet the partition is not admissible. -/
example : ttThreeTipsDisconnected ∉
    admissiblePartitions (nodeAddrs ttThreeTips) (leafAddrs ttThreeTips) := by
  rw [mem_admissiblePartitions]
  intro h
  have hc := (h {[], [false, false]} (by simp [ttThreeTipsDisconnected])).2
  rw [Finset.coe_insert, Finset.coe_singleton] at hc
  obtain ⟨p⟩ := hc.preconnected ⟨[], by simp⟩ ⟨[false, false], by simp⟩
  cases p with
  | cons hadj q =>
    rename_i w
    obtain ⟨w, hw⟩ := w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rw [SimpleGraph.induce_adj, addrGraph_adj] at hadj
    rcases hw with rfl | rfl <;> simp at hadj

/-! ### Counts -/

example : (postorderCounts ttCherry).ret = (2, 3) := rfl

example : (postorderCounts ttCherry).time = 5 := rfl

example : (postorderCounts ttThreeTips).ret = (5, 8) := rfl

example : (postorderCounts ttThreeTips).time = 10 := rfl

example : (postorderCounts ttBalancedFour).ret = (12, 21) := rfl

example : (postorderCounts ttBalancedFour).time = 15 := rfl

example : (postorderCounts (caterpillar 9)).ret = (4181, 6765) := rfl

example : (postorderCounts (caterpillar 9)).time = 45 := rfl

/-- The three-tip tree has five admissible partitions and its planted version eight. -/
example : #(admissiblePartitions (nodeAddrs ttThreeTips) (leafAddrs ttThreeTips)) = 5 ∧
    #(admissiblePartitions (plantedNodes ttThreeTips) (plantedTips ttThreeTips)) = 8 := by
  have h := ret_postorderCounts ttThreeTips
  rw [show (postorderCounts ttThreeTips).ret = (5, 8) from rfl, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- The two-tip tree has two admissible partitions, so `ttCherryPartition` and the partition joining
the root to the right tip are all of them. -/
example : #(admissiblePartitions (nodeAddrs ttCherry) (leafAddrs ttCherry)) = 2 := by
  have h := ret_postorderCounts ttCherry
  rw [show (postorderCounts ttCherry).ret = (2, 3) from rfl, Prod.mk.injEq] at h
  exact h.1.symm

/-- Proposition 1 on the two-tip tree, whose subtrees are single tips. -/
example : #(admissiblePartitions (nodeAddrs ttCherry) (leafAddrs ttCherry)) = 2 := by
  rw [card_admissiblePartitions_node, card_admissiblePartitions_nil,
    card_admissiblePartitions_plantedNil]

/-- Proposition 2 on the two-tip tree. -/
example : #(admissiblePartitions (plantedNodes ttCherry) (plantedTips ttCherry)) = 3 := by
  rw [card_admissiblePartitions_plantedNode, card_admissiblePartitions_node,
    card_admissiblePartitions_nil, card_admissiblePartitions_plantedNil]

/-- The balanced four-tip tree has twelve admissible partitions, fewer than the thirteen of the
caterpillar with four tips. -/
example : #(admissiblePartitions (nodeAddrs ttBalancedFour) (leafAddrs ttBalancedFour)) = 12 ∧
    #(admissiblePartitions (nodeAddrs (caterpillar 3)) (leafAddrs (caterpillar 3))) = 13 := by
  refine ⟨?_, ?_⟩
  · have h := ret_postorderCounts ttBalancedFour
    rw [show (postorderCounts ttBalancedFour).ret = (12, 21) from rfl, Prod.mk.injEq] at h
    exact h.1.symm
  · rw [(card_admissiblePartitions_caterpillar (tt_isCaterpillar_caterpillar 3)
      (numLeaves_caterpillar 3) (by norm_num)).1]
    rfl

/-- The caterpillar with ten tips has `4181` admissible partitions, the nineteenth Fibonacci
number. -/
example : #(admissiblePartitions (nodeAddrs (caterpillar 9)) (leafAddrs (caterpillar 9))) = 4181 :=
  card_admissiblePartitions_formulas.2.2.2.2.2 (caterpillar 9) (tt_isCaterpillar_caterpillar 9)
    (numLeaves_caterpillar 9)

/-- The cost on the ten-tip caterpillar is `5 (10 - 1)`. -/
example : (postorderCounts (caterpillar 9)).time = 5 * ((caterpillar 9).numLeaves - 1) :=
  time_postorderCounts _

example : Nat.fib 19 = 4181 := rfl

/-! ### Caterpillars -/

example : IsCaterpillar (caterpillar 9) ∧ (caterpillar 9).numLeaves = 10 :=
  ⟨tt_isCaterpillar_caterpillar 9, numLeaves_caterpillar 9⟩

example : IsCaterpillar ttThreeTips := Or.inr ⟨rfl, Or.inl ⟨rfl, trivial⟩⟩

example : ¬ IsCaterpillar ttBalancedFour := by simp [IsCaterpillar]

end DomainsTest.Biology.Epidemiology.TransmissionTrees
