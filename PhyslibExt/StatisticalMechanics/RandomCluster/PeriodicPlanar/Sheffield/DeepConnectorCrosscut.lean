/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.DeepConnectorCage

/-!
# Open crosscuts from finite deep connectors

A finite deep connector yields an open walk and a simple open crosscut of the right half-plane
from its lower boundary ray to its upper boundary ray.

## i. Overview

From a configuration in the finite deep connector event, joining the two arms through the deep
strip gives an open walk between the two exit points staying in the half-plane
(`…_openWalk`). Shortening it to a path between the two boundary vertices gives a simple open
crosscut whose plane drawing is injective (`…_simpleCrosscut`), which is the input of the
planar separation argument. Both results are proved unconditionally for `r ≤ R` (and `c < d`).

## ii. Key results

- `PeriodicPlaneEmbedding.finiteDeepOpenExitedJoinedBoundaryArmEvent_openWalk`.
- `PeriodicPlaneEmbedding.finiteDeepOpenExitedJoinedBoundaryArmEvent_simpleCrosscut`.

## iii. Table of contents

- A. Open walks and crosscuts

## iv. References

- S. Sheffield, *Random Surfaces*, Astérisque 304 (2005), Ch. 9.
-/

@[expose] public section

open Set SimpleGraph

namespace StatMech.FK.PeriodicPlanar

variable {V : Type*} [DecidableEq V] [Countable V]
  {P : PeriodicGraph V}

/-! ## A. Open walks and crosscuts -/

omit [Countable V] in
/-- For `r ≤ R`, a finite deep connector gives a lower boundary vertex `b` and an upper boundary
vertex `u`, each joined by an open edge to a vertex outside the half-plane, together with an open
walk from `b` to `u` all of whose vertices lie in the half-plane. -/
private lemma PeriodicPlaneEmbedding.finiteDeepOpenExitedJoinedBoundaryArmEvent_boundaryOpenWalk
    (E : PeriodicPlaneEmbedding P) {omega : ConfigSpace (Sym2 V)}
    {r R c d : Real} {width : Nat} {L U : Finset V}
    (hrR : r ≤ R)
    (h : omega ∈
      E.finiteDeepOpenExitedJoinedBoundaryArmEvent r R c d width L U) :
    ∃ b ∈ E.lowerBoundaryRayVertices r c, ∃ z : V,
      (P.openSubgraph omega).Adj b z ∧ z ∉ E.rightHalfPlaneVertices r ∧
    ∃ u ∈ E.upperBoundaryRayVertices r d, ∃ w : V,
      (P.openSubgraph omega).Adj u w ∧ w ∉ E.rightHalfPlaneVertices r ∧
    ∃ p : (P.openSubgraph omega).Walk b u,
      ∀ v ∈ p.support, v ∈ E.rightHalfPlaneVertices r := by
  rcases h.1.1 with
    ⟨x, hxL, hxInfinite, b, hb, _hbBoundary,
      z, hbz, hz, hbzOpen, hxb⟩
  rcases h.1.2 with
    ⟨y, hyU, hyInfinite, u, hu, _huBoundary,
      w, huw, hw, huwOpen, hyu⟩
  have hxy : omega ∈
      P.connectedWithinSet (E.rightHalfPlaneStripVertices R width) x y := by
    by_contra hnot
    apply h.2
    rw [PeriodicPlaneEmbedding.halfPlaneStripPairMergeErrorUnion]
    apply Set.mem_iUnion.2
    refine ⟨⟨(x, y), Finset.mem_product.2 ⟨hxL, hyU⟩⟩, ?_⟩
    exact ⟨⟨hxInfinite, hyInfinite⟩, hnot⟩
  obtain ⟨qxb, hqxb⟩ :=
    P.connectedWithinSet_exists_openSubgraphWalk hxb
  obtain ⟨qyu, hqyu⟩ :=
    P.connectedWithinSet_exists_openSubgraphWalk hyu
  obtain ⟨qxy, hqxy⟩ :=
    P.connectedWithinSet_exists_openSubgraphWalk hxy
  refine ⟨b, hb, z, ⟨hbz, hbzOpen⟩, hz, u, hu, w, ⟨huw, huwOpen⟩, hw,
    (qxb.reverse.append qxy).append qyu, ?_⟩
  intro v hv
  simp only [SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_reverse] at hv
  rcases hv with (hvLower | hvMiddle) | hvUpper
  · exact hqxb v (by simpa using hvLower)
  · exact hrR.trans
      (E.rightHalfPlaneStripVertices_subset R width (hqxy v hvMiddle))
  · exact hqyu v hvUpper

omit [Countable V] in
/-- A finite deep connector gives an open walk between two vertices just outside the half-plane,
through a lower and an upper boundary vertex, otherwise inside the half-plane. See also
`PeriodicPlaneEmbedding.finiteOpenExitedJoinedBoundaryArmEvent_openWalk`
(`Sheffield.HalfPlaneCage`), the case `R = r`. -/
lemma PeriodicPlaneEmbedding.finiteDeepOpenExitedJoinedBoundaryArmEvent_openWalk
    (E : PeriodicPlaneEmbedding P) {omega : ConfigSpace (Sym2 V)}
    {r R c d : Real} {width : Nat} {L U : Finset V}
    (hrR : r ≤ R)
    (h : omega ∈
      E.finiteDeepOpenExitedJoinedBoundaryArmEvent r R c d width L U) :
    ∃ b ∈ E.lowerBoundaryRayVertices r c, ∃ z : V,
      z ∉ E.rightHalfPlaneVertices r ∧
    ∃ u ∈ E.upperBoundaryRayVertices r d, ∃ w : V,
      w ∉ E.rightHalfPlaneVertices r ∧
    ∃ q : (P.openSubgraph omega).Walk z w,
      b ∈ q.support ∧ u ∈ q.support ∧
      ∀ v ∈ q.support, v = z ∨ v = w ∨
        v ∈ E.rightHalfPlaneVertices r := by
  obtain ⟨b, hb, z, hbz, hz, u, hu, w, huw, hw, p, hp⟩ :=
    E.finiteDeepOpenExitedJoinedBoundaryArmEvent_boundaryOpenWalk hrR h
  let q : (P.openSubgraph omega).Walk z w := (p.cons hbz.symm).concat huw
  refine ⟨b, hb, z, hz, u, hu, w, hw, q, ?_, ?_, ?_⟩
  · simp [q]
  · simp [q]
  · intro v hv
    simp only [q, SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_cons,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | hv) | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hp v hv))
    · exact Or.inr (Or.inl rfl)

omit [Countable V] in
/-- A finite deep connector gives a simple open path in the half-plane from a lower to an upper
boundary vertex, with injective plane drawing. See also
`PeriodicPlaneEmbedding.finiteJoinedBoundaryArmEvent_simpleCrosscut` (`Sheffield.Crosscut`). -/
lemma PeriodicPlaneEmbedding.finiteDeepOpenExitedJoinedBoundaryArmEvent_simpleCrosscut
    (E : PeriodicPlaneEmbedding P) {omega : ConfigSpace (Sym2 V)}
    {r R c d : Real} {width : Nat} {L U : Finset V}
    (hrR : r ≤ R) (hcd : c < d)
    (h : omega ∈
      E.finiteDeepOpenExitedJoinedBoundaryArmEvent r R c d width L U) :
    ∃ b ∈ E.lowerBoundaryRayVertices r c,
      ∃ u ∈ E.upperBoundaryRayVertices r d,
        ∃ q : P.graph.Walk b u,
          q.IsPath ∧ ¬q.Nil ∧
          Function.Injective (E.simpleWalkArc q) ∧
          (∀ {x y : V}, s(x, y) ∈ q.edges →
            omega s(x, y) = true) ∧
          ∀ v ∈ q.support, v ∈ E.rightHalfPlaneVertices r := by
  obtain ⟨b, hb, _z, _hbz, _hz, u, hu, _w, _huw, _hw, joined, hjoined⟩ :=
    E.finiteDeepOpenExitedJoinedBoundaryArmEvent_boundaryOpenWalk hrR h
  have hbu : b ≠ u := by
    intro hbu
    subst u
    have hbY := hb.2
    have huY := hu.2
    change E.vertexCoord b 1 ≤ c at hbY
    change d ≤ E.vertexCoord b 1 at huY
    linarith
  let qOpen : (P.openSubgraph omega).Walk b u := joined.toPath
  have hopenLe : P.openSubgraph omega ≤ P.graph := by
    intro v w hvw
    exact ((P.openSubgraph_adj omega v w).mp hvw).1
  let q : P.graph.Walk b u := qOpen.mapLe hopenLe
  have hqSupportOpen : qOpen.support ⊆ joined.support :=
    joined.support_toPath_subset_support
  have hqNil : ¬q.Nil := SimpleGraph.Walk.not_nil_of_ne hbu
  have hqOpenPath : qOpen.IsPath := by
    dsimp only [qOpen]
    exact joined.toPath.isPath
  have hqPath : q.IsPath := by
    exact hqOpenPath.mapLe hopenLe
  have hqEdges : q.edges = qOpen.edges := by
    exact SimpleGraph.Walk.edges_mapLe_eq_edges hopenLe qOpen
  have hqSupport : q.support = qOpen.support := by
    exact SimpleGraph.Walk.support_mapLe_eq_support hopenLe qOpen
  refine ⟨b, hb, u, hu, q, hqPath, hqNil,
    E.simpleWalkArc_injective_of_isPath q hqPath hqNil, ?_, ?_⟩
  · intro v w hvw
    rw [hqEdges] at hvw
    exact ((P.openSubgraph_adj omega _ _).mp (qOpen.adj_of_mem_edges hvw)).2
  · intro v hv
    rw [hqSupport] at hv
    exact hjoined v (hqSupportOpen hv)

end StatMech.FK.PeriodicPlanar
