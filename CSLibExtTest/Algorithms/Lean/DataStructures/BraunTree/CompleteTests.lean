/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Complete
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.PriorityQueue

/-!
# Complete / almost-complete tree tests

Concrete computations for `size1`, `minHeight`, `complete`, and
`acomplete` (all from `BraunTree.Basic`), plus the bridge theorems
in `BraunTree.Complete` (`height_acomplete`) and `Basic`
(`braun_acomplete`, `acomplete_height_optimal`,
`acomplete_minHeight_log`) applied to small trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BraunTree.CompleteTests

open BraunTree
open BraunTree.Complete

/-- `size1` counts leaves. -/
example : size1 (Tree.Node Tree.Leaf 1 Tree.Leaf) = 2 := by decide

/-- `size1 t = size t + 1`. -/
example : size1 (Tree.Node Tree.Leaf 1
    (Tree.Node Tree.Leaf 2 Tree.Leaf)) =
    size (Tree.Node Tree.Leaf 1
      (Tree.Node Tree.Leaf 2 Tree.Leaf)) + 1 :=
  size1_size _

/-- `minHeight` of a single-node tree and of a chain. -/
example : minHeight (Tree.Node Tree.Leaf 1 Tree.Leaf) = 1 := by decide

example : minHeight (Tree.Node (Tree.Node Tree.Leaf 1 Tree.Leaf) 2
    Tree.Leaf) = 1 := by decide

/-- `complete` holds for the empty tree and for a perfect tree. -/
example : complete (Tree.Leaf : Tree ℕ) := trivial

example : complete (Tree.Node (Tree.Node Tree.Leaf 1 Tree.Leaf) 2
    (Tree.Node Tree.Leaf 3 Tree.Leaf)) := by
  exact complete_node.mpr ⟨by rfl,
    complete_node.mpr ⟨by rfl, trivial, trivial⟩,
    complete_node.mpr ⟨by rfl, trivial, trivial⟩⟩

/-- `acomplete` holds for a Braun tree (via `braun_acomplete`). -/
example : acomplete (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) :=
  braun_acomplete (braun_insert 2 (braun_insert 1 trivial))

/-- `height_acomplete` on a small almost-complete tree. -/
example : height (Tree.Node Tree.Leaf 1
    (Tree.Node Tree.Leaf 2 Tree.Leaf)) =
    Nat.clog 2 (size (Tree.Node Tree.Leaf 1
      (Tree.Node Tree.Leaf 2 Tree.Leaf)) + 1) := by
  apply height_acomplete
  rw [acomplete_node]
  refine ⟨trivial, ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  rw [acomplete_node]
  exact ⟨trivial, trivial, Or.inl rfl⟩

/-- `Nat.clog 2` values. -/
example : Nat.clog 2 1 = 0 := by decide

example : Nat.clog 2 2 = 1 := by decide

example : Nat.clog 2 8 = 3 := by decide

example : Nat.clog 2 100 = 7 := by decide

/-- `acomplete_height_optimal`: almost-complete trees have minimal height. -/
example : acomplete (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) →
    size (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) ≤
      size (Tree.Node Tree.Leaf 1
        (Tree.Node Tree.Leaf 2 Tree.Leaf)) →
    height (insert 2 (insert 1 (Tree.Leaf : Tree ℕ))) ≤
      height (Tree.Node Tree.Leaf 1
        (Tree.Node Tree.Leaf 2 Tree.Leaf)) :=
  fun h hs => acomplete_height_optimal h hs

/-- `acomplete_minHeight_log` on a small almost-complete tree. -/
example : minHeight (Tree.Node Tree.Leaf 1
    (Tree.Node Tree.Leaf 2 Tree.Leaf)) =
    Nat.log2 (size (Tree.Node Tree.Leaf 1
      (Tree.Node Tree.Leaf 2 Tree.Leaf)) + 1) := by
  apply acomplete_minHeight_log
  rw [acomplete_node]
  refine ⟨trivial, ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  rw [acomplete_node]
  exact ⟨trivial, trivial, Or.inl rfl⟩

end Cslib.Algorithms.Lean.BraunTree.CompleteTests
