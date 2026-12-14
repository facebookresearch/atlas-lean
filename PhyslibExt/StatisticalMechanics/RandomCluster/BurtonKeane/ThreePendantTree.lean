/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TreeTripod
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeane.AnchoredLeafTrifCount

/-!
# Tripods joining three leaves

In a finite connected graph, three vertices of degree one are joined by a tripod: a tree with a hub
and three disjoint legs ending at them.

## i. Overview

Positive degree is preserved along reachability, and degree is monotone in the graph. From a
spanning tree of a connected graph, the union of the paths between three degree-one vertices is a
tripod whose hub has three stems, with each leg ending at one of the vertices. This tree is the
template programmed into a box in the finite-pattern construction of trifurcations.

## ii. Key results

- `tpt_degree_pos_of_connected` : vertices of a nontrivial connected graph have positive degree
- `three_pendant_vertices_have_tripod` : three degree-one vertices are joined by a tripod

## iii. Table of contents

- A. Results

## iv. References

- R. M. Burton and M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989),
  501–505.
- G. Grimmett, *Percolation*, 2nd ed., Springer (1999), §8.2.
-/

@[expose] public section

open Set SimpleGraph Finset

namespace StatMech.Percolation

/-! ## A. Results -/

private lemma tpt_degree_pos_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {x y : V} (hxy : x ≠ y) : 1 ≤ G.degree x := by
  exact Nat.succ_le_of_lt ((hG.preconnected x y).degree_pos_left hxy)

private lemma tpt_degree_pos_of_reachable_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hr : G.Reachable x y) (hxy : x ≠ y) : 1 ≤ G.degree x := by
  exact Nat.succ_le_of_lt (hr.degree_pos_left hxy)

private lemma tpt_degree_mono {V : Type*} [Fintype V]
    {F G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj]
    (hFG : F ≤ G) (x : V) : F.degree x ≤ G.degree x := by
  exact SimpleGraph.degree_le_of_le (v := x) hFG

/-- Let `H ≤ G` be simple graphs on a finite vertex type, both with decidable adjacency.
If `G.degree x = 1` and `x` reaches some vertex `y ≠ x` in `H`, then `H.degree x = 1`. -/
private lemma tpt_degree_eq_one_of_le {V : Type*} [Fintype V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) {x y : V} (hr : H.Reachable x y) (hxy : x ≠ y)
    (hdeg : G.degree x = 1) : H.degree x = 1 :=
  le_antisymm ((tpt_degree_mono hHG x).trans_eq hdeg)
    (tpt_degree_pos_of_reachable_ne H hr hxy)

-- The instance binder is kept so that existing callers and the statement are unchanged.
set_option linter.unusedDecidableInType false in
lemma three_pendant_vertices_have_tripod {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (p : Fin 3 → V) (hpinj : Function.Injective p)
    (hpdeg : ∀ i, G.degree (p i) = 1) :
    ∃ (C : Set V) (T : SimpleGraph C) (_ : DecidableRel T.Adj)
      (hub : C) (stem leaf : Fin 3 → C),
      T.IsTree ∧
      (∀ a b, T.Adj a b → G.Adj a.1 b.1) ∧
      Function.Injective stem ∧
      (∀ i, T.Adj hub (stem i)) ∧
      Function.Injective leaf ∧
      (∀ i, ∃ j, (leaf i).1 = p j) ∧
      (∀ i, (T.deleteIncidenceSet hub).Reachable (stem i) (leaf i)) ∧
      (∀ i, T.Reachable hub (leaf i)) ∧
      (∀ i j, i ≠ j →
        ¬ (T.deleteIncidenceSet hub).Reachable (leaf i) (leaf j)) := by
  classical
  obtain ⟨S, hSG, hStree⟩ := hG.exists_isTree_le
  let : DecidableRel S.Adj := Classical.decRel _
  have hpSdeg : ∀ i, S.degree (p i) = 1 := by
    intro i
    obtain ⟨j, hji⟩ := exists_ne i
    exact tpt_degree_eq_one_of_le hSG (hStree.connected.preconnected (p i) (p j))
      (hpinj.ne hji.symm) (hpdeg i)
  let B : V → Prop := fun v => ∃ i, p i = v
  let : DecidablePred B := Classical.decPred _
  obtain ⟨F, hFdec, hFS, hFac, hFleaf, hFpres⟩ :=
    StatMech.Walls.bc121_boundaryAnchored_subforest S B hStree.isAcyclic
  let : DecidableRel F.Adj := hFdec
  have hpFreach : ∀ i j, F.Reachable (p i) (p j) := by
    intro i j
    apply hFpres (p i) (p j) ⟨i, rfl⟩ ⟨j, rfl⟩
    exact hStree.connected.preconnected _ _
  have hpFdeg : ∀ i, F.degree (p i) = 1 := by
    intro i
    obtain ⟨j, hji⟩ := exists_ne i
    exact tpt_degree_eq_one_of_le hFS (hpFreach i j) (hpinj.ne hji.symm) (hpSdeg i)
  let C : Set V := {v | F.Reachable (p 0) v}
  let T : SimpleGraph C := F.induce C
  have hpC : ∀ i, p i ∈ C := fun i => hpFreach 0 i
  have hCclosed : ∀ {x y : V}, F.Adj x y → x ∈ C → y ∈ C := by
    intro x y hxy hx
    exact hx.trans hxy.reachable
  have hTconn : T.Connected := by
    rw [connected_iff]
    refine ⟨?_, ⟨p 0, hpC 0⟩⟩
    intro a b
    obtain ⟨pa⟩ := a.2
    obtain ⟨pb⟩ := b.2
    let q := pa.reverse.append pb
    have hqC : ∀ x ∈ q.support, x ∈ C := by
      intro x hx
      exact ⟨pa.append (q.takeUntil x hx)⟩
    exact ⟨q.induce C hqC⟩
  have hTac : T.IsAcyclic := hFac.induce C
  have hTtree : T.IsTree := ⟨hTconn, hTac⟩
  have hTdegree (x : C) : T.degree x = F.degree x.1 := by
    change (F.induce C).degree x = F.degree x.1
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro y hy
    exact hCclosed (SimpleGraph.mem_neighborSet F x.1 y |>.mp hy) x.2
  let pc : Fin 3 → C := fun i => ⟨p i, hpC i⟩
  have hpcinj : Function.Injective pc := fun i j h =>
    hpinj (congrArg Subtype.val h)
  have hpcdeg : ∀ i, T.degree (pc i) = 1 := by
    intro i
    rw [hTdegree]
    exact hpFdeg i
  obtain ⟨hub, hhub⟩ := ftt_branch_vertex_of_three_leaves T hTtree
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (hpcinj h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (hpcinj h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (hpcinj h))
    (hpcdeg 0) (hpcdeg 1) (hpcdeg 2)
  obtain ⟨stem, leaf, hsteminj, hstemadj, hleafinj, hleafdeg,
      hstemleaf, hleafcut⟩ :=
    ftt_finite_tree_tripod_with_stems T hTtree hhub
  have hleaf_terminal : ∀ i, ∃ j, (leaf i).1 = p j := by
    intro i
    have hFdeg1 : F.degree (leaf i).1 = 1 := by
      rw [← hTdegree (leaf i)]
      exact hleafdeg i
    obtain ⟨j, hj⟩ := hFleaf (leaf i).1 hFdeg1
    exact ⟨j, hj.symm⟩
  refine ⟨C, T, inferInstance, hub, stem, leaf, hTtree, ?_, hsteminj,
    hstemadj, hleafinj, hleaf_terminal, hstemleaf, ?_, hleafcut⟩
  · intro a b hab
    exact hSG (hFS hab)
  · intro i
    exact hTtree.connected.preconnected _ _

end StatMech.Percolation
