/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SegmentGraphs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Connected.Clopen

/-!
# Components of a locally finite union of closed connected pieces

Intersecting preconnected pieces belong to the same component. For the converse, local
finiteness makes every subunion of closed pieces closed, so a component cannot cross between
different connected components of the intersection graph.
-/

public section

open Set Topology

namespace Topology

variable {X ι : Type*} [TopologicalSpace X] {S : ι → Set X}

omit [TopologicalSpace X] in
private theorem overlap_reachable {i j : ι} {z : X} (hi : z ∈ S i) (hj : z ∈ S j) :
    (SimpleGraph.intersectionGraph S).Reachable i j := by
  rcases eq_or_ne i j with rfl | h
  · exact .refl _
  · exact SimpleGraph.Adj.reachable (SimpleGraph.intersectionGraph_adj.mpr ⟨h, z, hi, hj⟩)

private theorem closed_subunion (hl : LocallyFinite S) (hc : ∀ i, IsClosed (S i)) (p : ι → Prop) :
    IsClosed (⋃ i : Subtype p, S i.val) :=
  (hl.comp_injective (Subtype.val_injective (p := p))).isClosed_iUnion fun i ↦ hc i.val

/-- **Components of a locally finite closed union are read from its intersection graph.**
Let $(S_i)$ be a locally finite family of closed preconnected subsets of a topological space.
For $x\in S_i$, the component of $x$ within the union is the union of those $S_j$ reachable
from $i$ by a finite chain of intersecting pieces. Empty pieces elsewhere cause no exception.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.10, p. 272,
https://www.jirka.org/ra/, poses connectedness of a countable union of connected metric-space
subsets with a common point. The component formula under local finiteness and closedness is
an additional result. -/
theorem connectedComponentIn_iUnion_eq_reachable_union (hl : LocallyFinite S)
    (hc : ∀ i, IsClosed (S i)) (hp : ∀ i, IsPreconnected (S i)) {i : ι} {x : X} (hx : x ∈ S i) :
    connectedComponentIn (⋃ j, S j) x =
      ⋃ j : {j // (SimpleGraph.intersectionGraph S).Reachable i j}, S j.val := by
  let G := SimpleGraph.intersectionGraph S
  let W := ⋃ j, S j
  let A := ⋃ j : {j // G.Reachable i j}, S j.val
  let B := ⋃ j : {j // ¬ G.Reachable i j}, S j.val
  have hdis : Disjoint A B := Set.disjoint_left.mpr fun z hz hz' ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz'
    exact k.2 (j.2.trans (overlap_reachable hj hk))
  have hW : W ⊆ A ∪ B := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    by_cases h : G.Reachable i j
    · exact Or.inl (mem_iUnion_of_mem ⟨j, h⟩ hj)
    · exact Or.inr (mem_iUnion_of_mem ⟨j, h⟩ hj)
  have hxA : x ∈ A := mem_iUnion_of_mem ⟨i, .refl _⟩ hx
  apply Subset.antisymm
  · have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (F := W) (x := x)) A B (closed_subunion hl hc _)
      (closed_subunion hl hc _) ((connectedComponentIn_subset W x).trans hW)
      (by rw [hdis.inter_eq]; simp)
    exact hsplit.resolve_right fun h ↦ hdis.notMem_of_mem_left hxA
      (h (mem_connectedComponentIn (mem_iUnion_of_mem i hx)))
  · have hreach (j : ι) (h : G.Reachable i j) : S j ⊆ connectedComponentIn W x := by
      have hr := (SimpleGraph.reachable_iff_reflTransGen i j).mp h
      clear h
      induction hr with
      | refl => exact (hp i).subset_connectedComponentIn hx (subset_iUnion S i)
      | @tail a b _ hab ih =>
        obtain ⟨z, hza, hzb⟩ := (SimpleGraph.intersectionGraph_adj.mp hab).2
        rw [connectedComponentIn_eq (ih hza)]
        exact (hp b).subset_connectedComponentIn hzb (subset_iUnion S b)
    exact iUnion_subset fun j ↦ hreach _ j.2

/-- **Connectedness of a locally finite closed union is detected by its intersection graph.**
Suppose the pieces of a locally finite family are closed and connected. Their union is connected
if and only if the intersection graph on their indices is connected. The graph and topological
notions of connectedness here both require nonemptiness.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.10, p. 272,
https://www.jirka.org/ra/, asks for connectedness of a union when one point lies in every
piece; the graph equivalence is not posed in the exercise. -/
theorem isConnected_iUnion_iff_intersectionGraph_connected (hl : LocallyFinite S)
    (hc : ∀ i, IsClosed (S i)) (hs : ∀ i, IsConnected (S i)) :
    IsConnected (⋃ j, S j) ↔ (SimpleGraph.intersectionGraph S).Connected := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.nonempty
    obtain ⟨a, _⟩ := mem_iUnion.mp hx
    let _ : Nonempty ι := ⟨a⟩
    constructor
    intro i j
    obtain ⟨p, hpi⟩ := (hs i).nonempty
    obtain ⟨q, hqj⟩ := (hs j).nonempty
    have he := connectedComponentIn_iUnion_eq_reachable_union hl hc
      (fun k ↦ (hs k).isPreconnected) hpi
    rw [h.isPreconnected.connectedComponentIn (mem_iUnion_of_mem i hpi)] at he
    obtain ⟨k, hqk⟩ := mem_iUnion.mp (he ▸ mem_iUnion_of_mem j hqj)
    exact k.2.trans (overlap_reachable hqk hqj)
  · intro h
    let _ := h.nonempty
    apply IsConnected.iUnion_of_reflTransGen hs
    intro i j
    exact Relation.ReflTransGen.mono (fun _ _ hab ↦ (SimpleGraph.intersectionGraph_adj.mp hab).2)
      i j ((SimpleGraph.reachable_iff_reflTransGen i j).mp (h.preconnected i j))

end Topology
