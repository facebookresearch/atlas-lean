/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Tree.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic

/-! # The van Emde Boas layout of a complete binary tree

The cut separates all node paths into top paths and paths through the bottom trees.
The layout applies the same cut recursively to both pieces; the recursion uses their
level counts, so it need not recompute the height of each subtree.
-/

public section

namespace Cslib.Algorithms.Lean.VanEmdeBoasLayout

@[expose] section

/-- A complete binary tree has every level full; height counts node levels. -/
def IsComplete {α : Type*} : BinaryTree α → Prop
  | .nil => True
  | .node _ l r => IsComplete l ∧ IsComplete r ∧ l.height = r.height

/-- Node occurrences in preorder, identified by root-to-node paths.
`false` takes a left edge and `true` a right edge; the root has path `[]`. -/
def nodePaths {α : Type*} : BinaryTree α → List (List Bool)
  | .nil => []
  | .node _ l r =>
      [] :: ((nodePaths l).map (false :: ·) ++ (nodePaths r).map (true :: ·))

/-- The first `d` levels of a tree, retaining the original node labels. -/
def topTree {α : Type*} : ℕ → BinaryTree α → BinaryTree α
  | 0, _ => .nil
  | _ + 1, .nil => .nil
  | d + 1, .node a l r => .node a (topTree d l) (topTree d r)

/-- Subtrees rooted at depth `d`, paired with their root paths, in left-to-right order. -/
def bottomTrees {α : Type*} : ℕ → BinaryTree α → List (List Bool × BinaryTree α)
  | 0, .nil => []
  | 0, t@(.node _ _ _) => [([], t)]
  | _ + 1, .nil => []
  | d + 1, .node _ l r =>
      (bottomTrees d l).map (fun b => (false :: b.1, b.2)) ++
        (bottomTrees d r).map (fun b => (true :: b.1, b.2))

end

private theorem cut_spec {α : Type*} (d : ℕ) (t : BinaryTree α)
    (hc : IsComplete t) (hd : d < t.height) :
    (topTree d t).height = d ∧ IsComplete (topTree d t) ∧
    (bottomTrees d t).length = 2 ^ d ∧
    ∀ b ∈ bottomTrees d t, b.1.length = d ∧ IsComplete b.2 ∧ b.2.height = t.height - d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | nil => simp at hd
    | node a l r =>
      refine ⟨rfl, trivial, rfl, ?_⟩
      intro b hb
      obtain rfl : b = ([], .node a l r) := List.mem_singleton.mp hb
      exact ⟨rfl, hc, rfl⟩
  | succ d ih =>
    cases t with
    | nil => simp at hd
    | node a l r =>
      obtain ⟨hl, hr, he⟩ := hc
      have ht : (BinaryTree.node a l r).height = l.height + 1 := by simp [he]
      obtain ⟨htl, hcl, hnl, hbl⟩ := ih l hl (by omega)
      obtain ⟨htr, hcr, hnr, hbr⟩ := ih r hr (by omega)
      refine ⟨by simp [topTree, htl, htr], ⟨hcl, hcr, htl.trans htr.symm⟩,
        by simp [bottomTrees, hnl, hnr, Nat.pow_succ, Nat.mul_two], ?_⟩
      intro b hb
      simp only [bottomTrees, List.mem_append, List.mem_map] at hb
      rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨hp, hcx, hh⟩ := hbl x hx
        exact ⟨by simp [hp], hcx, by change x.2.height = _; omega⟩
      · obtain ⟨hp, hcx, hh⟩ := hbr x hx
        exact ⟨by simp [hp], hcx, by change x.2.height = _; omega⟩

private def belowPaths {α : Type*} (d : ℕ) (t : BinaryTree α) : List (List Bool) :=
  (bottomTrees d t).flatMap fun b => (nodePaths b.2).map (b.1 ++ ·)

private theorem belowPaths_node {α : Type*} (d : ℕ) (a : α) (l r : BinaryTree α) :
    belowPaths (d + 1) (.node a l r) =
      (belowPaths d l).map (false :: ·) ++ (belowPaths d r).map (true :: ·) := by
  simp only [belowPaths, bottomTrees, List.flatMap_append, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, List.cons_append]

-- The left bottom paths move past the right top paths when a cut is taken.
private theorem cut_perm {α : Type*} (d : ℕ) (t : BinaryTree α) :
    (nodePaths (topTree d t) ++ belowPaths d t).Perm (nodePaths t) := by
  induction d generalizing t with
  | zero => cases t <;> simp [topTree, nodePaths, belowPaths, bottomTrees, Function.comp_def]
  | succ d ih =>
    cases t with
    | nil => simp [topTree, nodePaths, belowPaths, bottomTrees]
    | node a l r =>
      have hl := (ih l).map (false :: ·)
      have hr := (ih r).map (true :: ·)
      simp only [List.map_append] at hl hr
      simp only [topTree, nodePaths, belowPaths_node, List.cons_append]
      apply List.Perm.cons
      refine List.Perm.trans ?_ (hl.append hr)
      simpa only [List.append_assoc] using
        (List.perm_append_comm_assoc ((nodePaths (topTree d r)).map (true :: ·))
          ((belowPaths d l).map (false :: ·)) ((belowPaths d r).map (true :: ·))).append_left
          ((nodePaths (topTree d l)).map (false :: ·))

private def layoutAt {α : Type*} (h : ℕ) (t : BinaryTree α) : List (List Bool) :=
  if _hs : 2 ≤ h then
    layoutAt (h / 2) (topTree (h / 2) t) ++ (bottomTrees (h / 2) t).flatMap
      (fun b => (layoutAt (h - h / 2) b.2).map (b.1 ++ ·))
  else nodePaths t
termination_by h
decreasing_by all_goals omega

private theorem layoutAt_perm {α : Type*} (h : ℕ) (t : BinaryTree α) :
    (layoutAt h t).Perm (nodePaths t) := by
  induction h using Nat.strongRecOn generalizing t with
  | ind h ih =>
    rw [layoutAt]
    split
    · rename_i hs
      apply List.Perm.trans _ (cut_perm (h / 2) t)
      exact (ih (h / 2) (by omega) _).append (List.Perm.flatMap_left _ fun b _ =>
        (ih (h - h / 2) (by omega) b.2).map (b.1 ++ ·))
    · exact .refl _

/-- **Prokop's recursive van Emde Boas layout of a complete binary tree.**
For arbitrary node labels, construct a layout whose contiguous array positions contain
each node occurrence exactly once, represented by its root-to-node path. A height-one tree
is stored as its single root. For height `h ≥ 2`, cut at depth `d = ⌊h/2⌋`: the top tree
has exactly `d` levels, and there are exactly `2^d` bottom trees, each complete and of height
`h - d = ⌈h/2⌉`. Store the recursively laid-out top tree first, followed by the recursively
laid-out bottom trees in left-to-right order, translating their paths back into the original
tree. Here complete means all levels are full, and `BinaryTree.height` counts node levels.

Sources: Harald Prokop, *Cache-Oblivious Algorithms*, S.M. thesis, MIT (1999), §10.2,
`L(T) = L(T₀) ‖ L(T₁) ‖ ⋯ ‖ L(Tₖ)`; Michael A. Bender, Erik D. Demaine, and
Martín Farach-Colton, *Cache-Oblivious B-Trees*, SIAM Journal on Computing 35(2) (2005). -/
def vanEmdeBoasLayout (α : Type*) :
    { layout : BinaryTree α → Array (List Bool) //
      (∀ t : BinaryTree α, IsComplete t → (layout t).toList.Perm (nodePaths t)) ∧
      (∀ a : α, layout (.node a .nil .nil) = #[[]]) ∧
      (∀ t : BinaryTree α, IsComplete t → 2 ≤ t.height →
        let h := t.height
        let d := h / 2
        let bottoms := bottomTrees d t
        (topTree d t).height = d ∧
        IsComplete (topTree d t) ∧
        bottoms.length = 2 ^ d ∧
        h - d = (h + 1) / 2 ∧
        (∀ b ∈ bottoms, b.1.length = d ∧ IsComplete b.2 ∧ b.2.height = h - d) ∧
        (layout t).toList = (layout (topTree d t)).toList ++
          bottoms.flatMap (fun b => (layout b.2).toList.map (b.1 ++ ·))) } := by
  refine ⟨fun t => (layoutAt t.height t).toArray, ?_, ?_, ?_⟩
  · intro t _
    simpa only [List.toList_toArray] using layoutAt_perm t.height t
  · intro a
    simp [layoutAt, nodePaths]
  · intro t hc hh
    let d := t.height / 2
    obtain ⟨ht, hct, hn, hb⟩ := cut_spec d t hc (by dsimp [d]; omega)
    refine ⟨ht, hct, hn, by omega, hb, ?_⟩
    dsimp only
    conv_lhs => rw [layoutAt, dite_eq_left hh]
    rw [ht]
    apply congrArg (_ ++ ·)
    apply List.flatMap_congr
    intro b hmem
    rw [(hb b hmem).2.2]

end Cslib.Algorithms.Lean.VanEmdeBoasLayout
