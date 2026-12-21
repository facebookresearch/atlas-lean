/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree.LowestCommonAncestor

/-! Checks for inclusive Euler-tour minima, tied visits, and distinct vertex labels. -/

namespace Cslib.Algorithms.Lean.EulerTourTree.LowestCommonAncestorTests

private def branching : Tree ℕ := .node 0 [.node 1 [.node 2 [], .node 3 [], .node 4 []], .node 5 []]
private theorem valid_branching : branching.Valid := by
  simp [Tree.valid_iff, branching, Tree.vertices_node]

private def visits (d : ℕ) : List (ℕ × ℕ) :=
  [(0,d), (1,d+1), (2,d+2), (1,d+1), (3,d+2), (1,d+1), (4,d+2), (1,d+1), (0,d), (5,d+1), (0,d)]
private theorem trace_eq (d : ℕ) : Tree.depthTour d branching = visits d := by
  simp [branching, Tree.depthTour_node, visits]

-- At initial depth 9, the interval between leaves 2 and 4 contains two visits to their
-- parent 1 (positions 3 and 5). Both have depth 10; the global root has depth 9 but is
-- outside the interval. Reversing the query does not change the answer.
private def minimizes (a b k : Fin 11) : Prop :=
  a ≤ k ∧ k ≤ b ∧ ∀ h : Fin 11, a ≤ h → h ≤ b → ((visits 9).get k).2 ≤ ((visits 9).get h).2
private instance instDecidableMinimizes (a b k : Fin 11) : Decidable (minimizes a b k) := by
  unfold minimizes; infer_instance

example : ∀ k : Fin 11, minimizes 2 6 k ↔ k = 3 ∨ k = 5 := by decide

private theorem cert (a b k : Fin 11) (ok : minimizes a b k) :
    let E := visits 9
    Tree.IsLowestCommonAncestor branching (E.get a).1 (E.get b).1 (E.get k).1 ∧
      Tree.IsLowestCommonAncestor branching (E.get b).1 (E.get a).1 (E.get k).1 := by
  have h := Tree.isLowestCommonAncestor_of_depthTour_minimum branching valid_branching 9
  rw [trace_eq] at h
  exact h a b k ok.1 ok.2.1 ok.2.2

example : Tree.IsLowestCommonAncestor branching 2 4 1 ∧
    Tree.IsLowestCommonAncestor branching 4 2 1 := cert 2 6 5 (by decide)

-- Two nonfirst visits to the same label enclose other descendants.
example : Tree.IsLowestCommonAncestor branching 1 1 1 := (cert 3 7 5 (by decide)).1

-- The first-occurrence API covers descending indices, not just left-to-right queries.
example : ∀ w, Tree.IsLowestCommonAncestor branching 4 2 w → w = 1 := by
  have h := Tree.lowest_common_ancestor_of_depth_minimum branching valid_branching 4 2
    (by simp [branching, Tree.vertices_node]) (by simp [branching, Tree.vertices_node])
  rw [← Tree.map_fst_depthTour 0 branching, trace_eq] at h
  obtain ⟨_, _, w, hw, _, labels⟩ := h
  have e : 1 = w := labels (⟨3, by decide⟩ : Fin (visits 0).length) (by decide)
  exact fun _ h' ↦ (h'.unique hw).trans e.symm

-- Equal first-occurrence queries have a singleton interval, including in a one-vertex tree.
example (w : ℕ) (hw : Tree.IsLowestCommonAncestor (.node 8 []) 8 8 w) : w = 8 := by
  have h := Tree.lowest_common_ancestor_of_depth_minimum (.node 8 [])
    (Tree.valid_singleton 8) 8 8 (by simp [Tree.vertices_node]) (by simp [Tree.vertices_node])
  have tour : Tree.depthTour 0 (.node (8 : ℕ) []) = [(8, 0)] := by simp [Tree.depthTour_node]
  rw [← Tree.map_fst_depthTour 0 (.node (8 : ℕ) []), tour] at h
  obtain ⟨_, _, z, hz, _, labels⟩ := h
  have he : 8 = z := labels ⟨0, by decide⟩ (by decide)
  exact (hw.unique hz).trans he.symm

-- Crossing out of the first subtree reaches the root rather than the internal vertex 1.
example : Tree.IsLowestCommonAncestor branching 3 5 0 := (cert 4 9 8 (by decide)).1

-- With two distinct children both labelled 1, the minimum between visits 1 and 3 is 0,
-- but the deterministic root path to the shared label is [0,1].
private def repeated : Tree ℕ := .node 0 [.node 1 [], .node 1 []]
example : ¬ repeated.Valid ∧ Tree.depthTour 0 repeated = [(0,0),(1,1),(0,0),(1,1),(0,0)] ∧
    ¬ Tree.IsLowestCommonAncestor repeated 1 1 0 := by
  refine ⟨by simp [Tree.valid_iff, repeated, Tree.vertices_node],
    by simp [repeated, Tree.depthTour_node], ?_⟩
  rintro ⟨p, q, hp, hq, _, _, max⟩
  have path : LinkCutTree.rootPath 1 repeated = some [0, 1] := by
    simp [repeated, LinkCutTree.rootPath, LinkCutTree.rootPath.rootPathList]
  rw [path] at hp hq
  obtain rfl := Option.some.inj hp
  obtain rfl := Option.some.inj hq
  exact (by decide : ¬ ([0, 1].idxOf 1 ≤ [0, 1].idxOf 0)) (max 1 (by decide) (by decide))

end Cslib.Algorithms.Lean.EulerTourTree.LowestCommonAncestorTests
