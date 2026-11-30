/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.NormNum
import MathlibExt.GameTheory.MulticastCostSharing

namespace MathlibExt.GameTheory.Multicast

open SimpleGraph

-- Vertex 0 is the root, 1 is the branch point, and 2 and 3 are the endpoints.
private abbrev fork : SimpleGraph (Fin 4) := starGraph 1

private theorem adj01 : fork.Adj 0 1 := by decide
private theorem adj12 : fork.Adj 1 2 := by decide
private theorem adj13 : fork.Adj 1 3 := by decide

private def trunk : fork.edgeSet := ⟨s(0, 1), adj01⟩
private def left : fork.edgeSet := ⟨s(1, 2), adj12⟩
private def right : fork.edgeSet := ⟨s(1, 3), adj13⟩

private noncomputable abbrev sample : MulticastInstance (Fin 4) (Fin 4) where
  tree := fork
  isTree := isTree_starGraph 1
  root := 0
  linkCost e := if e = trunk then 5 else if e = left then 2 else 3
  receiverAt j := if j = 0 ∨ j = 3 then 2 else if j = 1 then 3 else 0
  value j := if j = 0 then 4 else if j = 1 then 9 else 0

private def leftPath : fork.Walk 0 2 := .cons adj01 (.cons adj12 .nil)
private def rightPath : fork.Walk 0 3 := .cons adj01 (.cons adj13 .nil)

private theorem leftPath_isPath : leftPath.IsPath := by
  rw [Walk.isPath_def]
  change ([0, 1, 2] : List (Fin 4)).Nodup
  decide

private theorem rightPath_isPath : rightPath.IsPath := by
  rw [Walk.isPath_def]
  change ([0, 1, 3] : List (Fin 4)).Nodup
  decide

private theorem chosenPath_eq {j : Fin 4} {p : sample.tree.Walk sample.root (sample.receiverAt j)}
    (hp : p.IsPath) :
    (sample.isTree.existsUnique_path sample.root (sample.receiverAt j)).exists.choose = p :=
  let h := sample.isTree.existsUnique_path sample.root (sample.receiverAt j)
  h.unique h.exists.choose_spec hp

private theorem deliveryEdges_left : sample.deliveryEdges {0} = {trunk, left} := by
  classical
  ext e
  simp only [MulticastInstance.deliveryEdges, Finset.singleton_biUnion, Finset.mem_subtype,
    List.mem_toFinset, chosenPath_eq (j := 0) leftPath_isPath]
  simp [leftPath, trunk, left, ← Subtype.val_inj]

private theorem deliveryEdges_both : sample.deliveryEdges {0, 1} = {trunk, left, right} := by
  classical
  ext e
  simp only [MulticastInstance.deliveryEdges, Finset.biUnion_insert, Finset.singleton_biUnion,
    Finset.mem_union, Finset.mem_subtype, List.mem_toFinset, chosenPath_eq (j := 0) leftPath_isPath,
    chosenPath_eq (j := 1) rightPath_isPath]
  simp only [leftPath, rightPath, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false, Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, trunk, left, right]
  tauto

private theorem trunk_ne_left : trunk ≠ left := by decide
private theorem trunk_ne_right : trunk ≠ right := by decide
private theorem left_ne_right : left ≠ right := by decide

-- The trunk costs 5; the two branches cost 2 and 3. Serving both pays 10, not 15.
example : (sample.cost {0, 1} : ℝ) = 10 := by
  rw [MulticastInstance.cost, deliveryEdges_both, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · norm_num [sample, trunk_ne_left.symm, trunk_ne_right.symm, left_ne_right.symm]
  · simp [left_ne_right]
  · simp [trunk_ne_left, trunk_ne_right]

-- Empty service and service only at the source both cost zero.
example : sample.cost ∅ = 0 := by
  simp [MulticastInstance.cost, MulticastInstance.deliveryEdges]

example : sample.cost {2} = 0 := by
  classical
  have hnil : (Walk.nil : fork.Walk 0 0).IsPath := Walk.IsPath.nil
  have he : sample.deliveryEdges {2} = ∅ := by
    ext e
    simp only [MulticastInstance.deliveryEdges, Finset.singleton_biUnion, Finset.mem_subtype,
      List.mem_toFinset, chosenPath_eq (j := 2) hnil]
    simp
  simp [MulticastInstance.cost, he]

-- Receivers 0 and 3 are co-located but distinct. Their link set is unchanged.
example : sample.deliveryEdges {0, 3} = {trunk, left} := by
  rw [← deliveryEdges_left]
  classical
  ext e
  simp only [MulticastInstance.deliveryEdges, Finset.biUnion_insert, Finset.singleton_biUnion,
    Finset.mem_union, Finset.mem_subtype, List.mem_toFinset,
    chosenPath_eq (j := 0) leftPath_isPath]
  simp

-- The value of the left receiver is 4, less than its path cost of 7.
example : sample.netWelfare {0} = -3 := by
  rw [MulticastInstance.netWelfare, MulticastInstance.cost, deliveryEdges_left,
    Finset.sum_singleton, Finset.sum_insert, Finset.sum_singleton]
  · norm_num [sample, trunk_ne_left.symm]
  · simp [trunk_ne_left]

example : sample.netWelfare ∅ = 0 := by
  simp [MulticastInstance.netWelfare, MulticastInstance.cost, MulticastInstance.deliveryEdges]

-- Ordinary-import cooperative game client: the characteristic value is positive cost.
example : sample.costGame.charFun (↑({0} : Finset (Fin 4)) : Set (Fin 4)) = 7 := by
  change (sample.cost (({0} : Finset (Fin 4)).finite_toSet.toFinset) : ℝ) = 7
  rw [Finset.finite_toSet_toFinset, MulticastInstance.cost, deliveryEdges_left,
    Finset.sum_insert, Finset.sum_singleton]
  · norm_num [sample, trunk_ne_left.symm]
  · simp [trunk_ne_left]

private noncomputable def reportExample : Mechanism (Fin 4) where
  served reports := if reports 0 = 0 then ∅ else {0}
  charge _ _ := 2

example : reportExample.served (fun _ => 0) = ∅ := by
  simp [reportExample]

example : ∃ j : ↥(reportExample.served fun _ => 3),
    (j : Fin 4) = 0 ∧ reportExample.charge (fun _ => 3) j = 2 := by
  refine ⟨⟨0, ?_⟩, rfl, rfl⟩
  norm_num [reportExample]

end MathlibExt.GameTheory.Multicast
