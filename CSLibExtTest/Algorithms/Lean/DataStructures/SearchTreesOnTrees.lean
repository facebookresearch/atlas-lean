/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Search and rotation tests on a genuinely branching underlying tree. -/

namespace CSLibExtTest.Algorithms.Lean.SearchTreesOnTrees

open Cslib.Algorithms.Lean.SearchTreesOnTrees

private abbrev V := Fin 4
private abbrev star := SimpleGraph.starGraph (0 : V)
private def rooted : RootedTree 4 where
  root := 0
  parent _ := 0
  depth v := if v = 0 then 1 else 2
  root_parent := rfl
  root_depth := rfl
  parent_depth v ne := by simp [ne]

private theorem child_iff (r v : V) : Child rooted r v ↔ r = 0 ∧ v ≠ 0 := by
  change (v ≠ 0 ∧ 0 = r) ↔ _; tauto

private theorem descendant_iff (r v : V) : Descendant rooted r v ↔ r = 0 ∨ r = v := by
  constructor
  · intro h; induction h with
    | refl => exact Or.inr rfl
    | tail _ edge ih => exact Or.inl (ih.elim id (fun eq => eq.trans ((child_iff ..).mp edge).1))
  · rintro (rfl | rfl)
    · by_cases h : v = 0
      · subst v; exact .refl
      · exact .single ((child_iff ..).mpr ⟨rfl, h⟩)
    · exact .refl

private theorem proper_iff_child (r v : V) :
    (Descendant rooted r v ∧ v ≠ r) ↔ Child rooted r v := by
  rw [descendant_iff, child_iff]; aesop

private theorem deleted_edgeless (r : V) : DeletedSubtree star rooted r = ⊥ := by
  ext u v; change star.Adj u.val v.val ↔ False
  have hu := (child_iff ..).mp ((proper_iff_child ..).mp u.property)
  have hv := (child_iff ..).mp ((proper_iff_child ..).mp v.property)
  simp [SimpleGraph.starGraph_adj, hu.2, hv.2]

private noncomputable def starTree : Tree star := by
  refine ⟨rooted, SimpleGraph.isTree_starGraph _, fun r => ?_⟩
  let verts := {v : V // Descendant rooted r v ∧ v ≠ r}
  let G := DeletedSubtree star rooted r
  let toVert := Equiv.subtypeEquivRight (fun v => (proper_iff_child r v).symm)
  have same {x y : verts} : G.connectedComponentMk x = G.connectedComponentMk y ↔ x = y := by
    rw [SimpleGraph.ConnectedComponent.eq]; change (DeletedSubtree star rooted r).Reachable x y ↔ _
    rw [deleted_edgeless, SimpleGraph.reachable_bot]
  let component : verts ≃ G.ConnectedComponent := Equiv.ofBijective G.connectedComponentMk
    ⟨fun _ _ eq => same.mp eq, fun c => c.ind (fun v => ⟨v, rfl⟩)⟩
  refine ⟨toVert.trans component, fun ch v => ?_⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  change G.connectedComponentMk v = G.connectedComponentMk (toVert ch) ↔ _
  rw [same, descendant_iff]; have ne := ((child_iff ..).mp ch.property).2
  change v = toVert ch ↔ ch.val = 0 ∨ ch.val = v.val
  simp only [ne, false_or]
  exact ⟨fun eq => (congrArg Subtype.val eq).symm, fun eq => Subtype.ext eq.symm⟩

example : StaticSearch starTree 3 [.child 0 3] := by
  refine ⟨?_, [0, 3], .cons ?_ (.nil _)⟩
  · simp
  · exact ⟨rfl, rfl, rfl, by decide, rfl⟩

-- Static search must terminate at the target: a different leaf may be a legal move,
-- but that one move does not constitute a static search for 3.
example : ¬ StaticSearch starTree 3 [.child 0 1] := by
  rintro ⟨_, vs, walk⟩; cases walk with
  | cons step rest => cases rest; obtain ⟨_, _, bad, _⟩ := step; exact (by decide : (3 : V) ≠ 1) bad

example (ops) (h : StaticSearch starTree 3 ops) : ops.length = 1 := by
  have cost := h.cost_eq
  change 1 + ops.length = 2 at cost; omega

-- On a star, promoting leaf 3 makes the old center its child and leaves the other
-- two leaves attached to that center. The defining equations also force uniqueness.
private theorem starPromotion (spec : Specification) : ∃ T : Tree star,
    Rotates star starTree T 3 ∧ T.val.root = 3 ∧ T.val.parent 0 = 3 ∧
    T.val.parent 1 = 0 ∧ T.val.parent 2 = 0 ∧ T.val.depth 1 = 3 ∧
    ∀ U, Rotates star starTree U 3 → U = T := by
  classical
  obtain ⟨T, rot⟩ := spec.rotation_exists starTree 3 (by decide)
  have root : T.val.root = 3 := rot.2.1
  have center : T.val.parent 0 = 3 := rot.2.2 0
  have stays (x : V) (hx : x ≠ 3) (hn : x ≠ 0) : T.val.parent x = 0 := by
    have eq := rot.2.2 x
    have hn' : x ≠ starTree.val.parent 3 := hn
    simp only [ite_eq_right hx, ite_eq_right hn'] at eq
    split at eq <;> exact eq
  have depth0 := T.val.parent_depth 0 (root ▸ (by decide : (0 : V) ≠ 3))
  have depth1 := T.val.parent_depth 1 (root ▸ (by decide : (1 : V) ≠ 3))
  have rootDepth := T.val.root_depth; rw [root] at rootDepth
  have one := stays 1 (by decide) (by decide)
  exact ⟨T, rot, root, center, one, stays 2 (by decide) (by decide), by
    rw [depth1, one, depth0, center, rootDepth], fun _ hu => hu.unique rot⟩

-- A binary rotation with a nonempty middle subtree. The first walk visits its request,
-- rotates, then moves *off* the new root. A fresh request for that root costs one.
open Cslib.Algorithms.Lean.BinarySearchTree in
private def before : AccessModel.Tree 3 where
  tree := .node 2 (.node 0 .nil (.node 1 .nil .nil)) .nil
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full x := by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;> simp

open Cslib.Algorithms.Lean.BinarySearchTree in
private def afterTree : AccessModel.Tree 3 where
  tree := .node 0 .nil (.node 2 (.node 1 .nil .nil) .nil)
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full x := by rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;> simp

open Cslib.Algorithms.Lean.BinarySearchTree in
private theorem pathRotation (spec : Specification) :
    let E := spec.path_equiv 3
    ∃ plan : List (List (Primitive 3)),
      plan.map (List.map ToBSTPrimitive) = [[.left, .rotate, .right], []] ∧
        Serves (E before) [0, 0] plan (E afterTree) 5 := by
  apply (spec.path_serves before afterTree _ _ _).mp
  let a : AccessModel.Cursor 3 := ⟨2, .node 0 .nil (.node 1 .nil .nil), .nil, []⟩
  let b : AccessModel.Cursor 3 := ⟨2, .node 1 .nil .nil, .nil, [.right 0 .nil]⟩
  let c : AccessModel.Cursor 3 := ⟨0, .nil, .node 2 (.node 1 .nil .nil) .nil, []⟩
  exact ⟨afterTree, 1,
    ⟨a, b, [2, 0, 0, 2], rfl, rfl, .cons .left (.cons .rotateLeftChild (.cons .right (.nil _))),
      by decide, rfl⟩,
    ⟨afterTree, 0, ⟨c, c, [0], rfl, rfl, .nil _, by decide, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩

-- No phantom tree on the empty path: the equivalence has empty source and target.
example (t : Tree (SimpleGraph.pathGraph 0)) : False := t.val.root.elim0

-- The child key 1 is transferred from the promoted 0 to the demoted 2. Path orientation
-- is by numeric labels, even though the pointer model itself has unordered children.
example : Child ((pathEquiv 3) before).val 0 1 ∧ Child ((pathEquiv 3) afterTree).val 2 1 ∧
    ¬ Child ((pathEquiv 3) afterTree).val 0 1 := by
  rw [pathEquiv_child, pathEquiv_child, pathEquiv_child]
  simp [before, afterTree, BinaryChild, BinaryRoot]

-- Exercise the packaged definition itself, rather than assuming the specification fields.
example : ∃ T : Tree star, Rotates star starTree T 3 ∧ T.val.depth 1 = 3 := by
  obtain ⟨T, rot, _, _, _, _, depth, _⟩ := starPromotion searchTreesOnTrees
  exact ⟨T, rot, depth⟩

example : ∃ plan : List (List (Primitive 3)),
    plan.map (List.map ToBSTPrimitive) = [[.left, .rotate, .right], []] ∧
    Serves ((searchTreesOnTrees.path_equiv 3) before) [0, 0] plan
      ((searchTreesOnTrees.path_equiv 3) afterTree) 5 := pathRotation searchTreesOnTrees

-- A right move at the maximal root is illegal. Reflection prevents any graph plan with
-- this translation from being accepted, even when the requested root was already visited.
open Cslib.Algorithms.Lean.BinarySearchTree in
example (T : AccessModel.Tree 3) (plan : List (List (Primitive 3)))
    (labels : plan.map (List.map ToBSTPrimitive) = [[.right]]) :
    ¬ Serves ((searchTreesOnTrees.path_equiv 3) before) [2] plan
      ((searchTreesOnTrees.path_equiv 3) T) 2 := by
  intro served
  have bad := (searchTreesOnTrees.path_serves before T [2] [[.right]] 2).mpr ⟨plan, labels, served⟩
  obtain ⟨_, _, ⟨⟨k, l, r, ctx⟩, _, _, rfl, tree, walk, _, _⟩, _, _⟩ := bad
  change BinaryTree.node k l r = before.tree at tree
  cases tree
  cases walk with | cons first _ => cases first

-- Full key coverage does not require two nonempty children. On the two-key path the
-- smaller key may be the root with only a right child. A root visit costs one, not zero.
open Cslib.Algorithms.Lean.BinarySearchTree in
private def oneChild : AccessModel.Tree 2 where
  tree := .node 0 .nil (.node 1 .nil .nil)
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full x := by rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp

example : Child ((pathEquiv 2) oneChild).val 0 1 ∧
    ((pathEquiv 2) oneChild).val.depth 0 = 1 := by
  constructor
  · rw [pathEquiv_child]; simp [oneChild, BinaryChild, BinaryRoot]
  · have rt := pathEquiv_root oneChild
    obtain ⟨l, r, eq⟩ := rt
    have key : ((pathEquiv 2) oneChild).val.root = 0 := by
      change BinaryTree.node 0 .nil (.node 1 .nil .nil) = .node _ l r at eq
      exact (BinaryTree.node.inj eq).1.symm
    simpa only [key] using ((pathEquiv 2) oneChild).val.root_depth

end CSLibExtTest.Algorithms.Lean.SearchTreesOnTrees
