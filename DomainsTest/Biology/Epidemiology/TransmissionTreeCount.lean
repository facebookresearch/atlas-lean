/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TransmissionTreeCount

/-!
# Tests for counting transmission trees compatible with a phylogeny

Adjacency in `addrGraph`; the node and tip sets of small trees and of their planted versions; an
explicit admissible partition of the two-tip tree and two partitions that are not admissible, one
failing the tip condition and one failing connectivity; `postorderCounts` evaluated on the two-tip
tree, the three-tip tree, the balanced four-tip tree and the caterpillar with ten tips, with the
counts it gives through `card_admissiblePartitions_formulas` (`2` and `3`, `5` and `8`, `12` and
`21`, `4181`, matching Hall and Colijn's five transmission trees on a three-tip phylogeny and eight
partitions of its unrooted version); and `IsCaterpillar` on these trees.
-/

namespace DomainsTest.Biology.Epidemiology.TransmissionTrees

open Finset MathlibExt.Biology.PopulationGenetics.CoalescentHistories
open Domains.Biology.Epidemiology.TransmissionTrees

/-- The tree with two tips. -/
abbrev cherry : BinaryTree Unit := .node () .nil .nil

/-- The tree with three tips. -/
abbrev threeTips : BinaryTree Unit := .node () cherry .nil

/-- The balanced tree with four tips. -/
abbrev balancedFour : BinaryTree Unit := .node () cherry cherry

/-- The caterpillar with `n + 1` tips, each internal node having a tip as its right child. -/
def comb : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () (comb n) .nil

theorem isCaterpillar_comb : ∀ n, IsCaterpillar (comb n)
  | 0 => trivial
  | n + 1 => Or.inr ⟨rfl, isCaterpillar_comb n⟩

theorem numLeaves_comb : ∀ n, (comb n).numLeaves = n + 1
  | 0 => rfl
  | n + 1 => by simp [comb, numLeaves_comb n]

/-! ### Nodes and tips -/

example : addrGraph.Adj [false] [false, true] := addrGraph_adj.2 (Or.inl ⟨true, rfl⟩)

example : addrGraph.Adj [true, false] [true] := addrGraph_adj.2 (Or.inr ⟨false, rfl⟩)

example : ¬ addrGraph.Adj [] [false, true] := by simp [addrGraph_adj]

example : ¬ addrGraph.Adj [false] [true] := by simp [addrGraph_adj]

example : nodeAddrs cherry = {[], [false], [true]} := by decide

example : leafAddrs cherry = {[false], [true]} := by decide

example : plantedNodes .nil = {[], [false]} := by decide

example : plantedTips .nil = {[], [false]} := by decide

example : plantedNodes cherry = {[], [false], [false, false], [false, true]} := by decide

example : plantedTips cherry = {[], [false, false], [false, true]} := by decide

example : leafAddrs threeTips = {[false, false], [false, true], [true]} := by decide

/-! ### Admissible and non-admissible partitions -/

private theorem connected_singleton (v : List Bool) :
    (addrGraph.induce ({v} : Set (List Bool))).Connected := by
  have : Nonempty ({v} : Set (List Bool)) := ⟨⟨v, rfl⟩⟩
  exact ⟨fun x y => by rw [Subsingleton.elim x y]⟩

/-- The partition `{{root, left tip}, {right tip}}` of the two-tip tree. -/
def cherryPartition : Finpartition (nodeAddrs cherry) where
  parts := {{[], [false]}, {[true]}}
  supIndep := by
    rw [Finset.supIndep_pair (by decide)]
    decide
  sup_parts := by decide
  bot_notMem := by decide

/-- The root joined to the left tip, with the right tip alone, is admissible. -/
example : cherryPartition ∈ admissiblePartitions (nodeAddrs cherry) (leafAddrs cherry) := by
  rw [mem_admissiblePartitions]
  intro s hs
  simp only [cherryPartition, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · refine ⟨by decide, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact SimpleGraph.induce_pair_connected_of_adj (addrGraph_adj.2 (Or.inl ⟨false, rfl⟩))
  · refine ⟨by decide, ?_⟩
    rw [Finset.coe_singleton]
    exact connected_singleton _

/-- The partition of the two-tip tree with a single part, which holds both tips. -/
def cherryOnePart : Finpartition (nodeAddrs cherry) where
  parts := {{[], [false], [true]}}
  supIndep := Finset.supIndep_singleton _ _
  sup_parts := by decide
  bot_notMem := by decide

/-- A part with two tips is not allowed. -/
example : cherryOnePart ∉ admissiblePartitions (nodeAddrs cherry) (leafAddrs cherry) := by
  rw [mem_admissiblePartitions]
  intro h
  have := (h {[], [false], [true]} (by simp [cherryOnePart])).1
  revert this
  decide

/-- A partition of the three-tip tree whose parts each hold one tip, but whose part
`{root, leftmost tip}` is not connected. -/
def threeTipsDisconnected : Finpartition (nodeAddrs threeTips) where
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
example :
    threeTipsDisconnected ∉ admissiblePartitions (nodeAddrs threeTips) (leafAddrs threeTips) := by
  rw [mem_admissiblePartitions]
  intro h
  have hc := (h {[], [false, false]} (by simp [threeTipsDisconnected])).2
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

example : postorderCounts cherry = (2, 3, 5) := rfl

example : postorderCounts threeTips = (5, 8, 10) := rfl

example : postorderCounts balancedFour = (12, 21, 15) := rfl

example : postorderCounts (comb 9) = (4181, 6765, 45) := rfl

/-- The three-tip tree has five admissible partitions and its planted version eight. -/
example : #(admissiblePartitions (nodeAddrs threeTips) (leafAddrs threeTips)) = 5 ∧
    #(admissiblePartitions (plantedNodes threeTips) (plantedTips threeTips)) = 8 := by
  have h := card_admissiblePartitions_formulas.2.2.2.1 threeTips
  rw [show postorderCounts threeTips = (5, 8, 10) from rfl] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.1.symm⟩

/-- The two-tip tree has two admissible partitions, so `cherryPartition` and the partition joining
the root to the right tip are all of them. -/
example : #(admissiblePartitions (nodeAddrs cherry) (leafAddrs cherry)) = 2 := by
  have h := card_admissiblePartitions_formulas.2.2.2.1 cherry
  rw [show postorderCounts cherry = (2, 3, 5) from rfl] at h
  simp only [Prod.mk.injEq] at h
  exact h.1.symm

/-- The balanced four-tip tree has twelve admissible partitions, fewer than the thirteen of the
caterpillar with four tips. -/
example : #(admissiblePartitions (nodeAddrs balancedFour) (leafAddrs balancedFour)) = 12 ∧
    #(admissiblePartitions (nodeAddrs (comb 3)) (leafAddrs (comb 3))) = 13 := by
  refine ⟨?_, ?_⟩
  · have h := card_admissiblePartitions_formulas.2.2.2.1 balancedFour
    rw [show postorderCounts balancedFour = (12, 21, 15) from rfl] at h
    simp only [Prod.mk.injEq] at h
    exact h.1.symm
  · rw [(card_admissiblePartitions_formulas.2.2.2.2.1 (comb 3) 4 (isCaterpillar_comb 3)
      (numLeaves_comb 3) (by norm_num)).1]
    rfl

/-- The caterpillar with ten tips has `4181` admissible partitions, the nineteenth Fibonacci
number. -/
example : #(admissiblePartitions (nodeAddrs (comb 9)) (leafAddrs (comb 9))) = 4181 :=
  card_admissiblePartitions_formulas.2.2.2.2.2 (comb 9) (isCaterpillar_comb 9) (numLeaves_comb 9)

example : Nat.fib 19 = 4181 := rfl

/-! ### Caterpillars -/

example : IsCaterpillar threeTips := Or.inr ⟨rfl, Or.inl ⟨rfl, trivial⟩⟩

example : ¬ IsCaterpillar balancedFour := by simp [IsCaterpillar]

end DomainsTest.Biology.Epidemiology.TransmissionTrees
