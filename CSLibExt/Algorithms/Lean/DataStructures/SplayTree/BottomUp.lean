/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree

/-!
# Bottom-up splaying with a rotation count

Standard Sleator–Tarjan bottom-up splaying pairs the edges of the search path from the accessed
node upward, with a final zig only at the root when the depth is odd. This differs from
`SplayTree.splay`, which pairs them from the root: on the left spine `4 → 3 → 2 → 1`, the
increasing scan `1, 2, 3, 4` costs 8 single rotations bottom-up and 7 top-down.

## Main definitions

* `Cslib.Algorithms.Lean.SplayTree.bottomUpSplayWithRotations`: the splayed tree and its number
  of single rotations.
* `Cslib.Algorithms.Lean.SplayTree.bottomUpSplayRun`: the tree after a sequence of accesses.

## References

* Robert E. Tarjan, "Sequential Access in Splay Trees Takes Linear Time", Combinatorica 5(4)
  (1985).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SplayTree

/-- An ancestor on a binary-search path, recording which child was followed and the sibling
subtree. Ancestors are stored with the nearest parent first. -/
inductive BottomUpFrame (α : Type*) where
  | left (key : α) (right : BinaryTree α)
  | right (key : α) (left : BinaryTree α)

/-- Find the accessed node, or the last node visited for an absent key, retaining its ancestors
in nearest-parent-first order. -/
def bottomUpSearch {α : Type*} [LinearOrder α] (x : α) :
    BinaryTree α → List (BottomUpFrame α) → BinaryTree α × List (BottomUpFrame α)
  | .nil, path => (.nil, path)
  | t@(.node k l r), path =>
      if x = k then (t, path)
      else if x < k then
        match l with
        | .nil => (t, path)
        | .node _ _ _ => bottomUpSearch x l (.left k r :: path)
      else
        match r with
        | .nil => (t, path)
        | .node _ _ _ => bottomUpSearch x r (.right k l :: path)

/-- Splay the focused node upward and count single rotations. Two ancestors give a zig-zig
or zig-zag step; a single remaining ancestor gives the final zig at the root. In a zig-zig
step the grandparent-parent edge is rotated first. -/
def bottomUpSplayAux {α : Type*} (key : α) (left right : BinaryTree α) :
    List (BottomUpFrame α) → BinaryTree α × Nat
  | [] => (.node key left right, 0)
  | [.left p pr] => (.node key left (.node p right pr), 1)
  | [.right p pl] => (.node key (.node p pl left) right, 1)
  | .left p pr :: .left g gr :: path =>
      let result := bottomUpSplayAux key left (.node p right (.node g pr gr)) path
      (result.1, result.2 + 2)
  | .left p pr :: .right g gl :: path =>
      let result := bottomUpSplayAux key (.node g gl left) (.node p right pr) path
      (result.1, result.2 + 2)
  | .right p pl :: .left g gr :: path =>
      let result := bottomUpSplayAux key (.node p pl left) (.node g right gr) path
      (result.1, result.2 + 2)
  | .right p pl :: .right g gl :: path =>
      let result := bottomUpSplayAux key (.node p (.node g gl pl) left) right path
      (result.1, result.2 + 2)

/-- Standard Sleator-Tarjan bottom-up splaying, together with its number of single rotations.
The search path is paired from the accessed node upward, leaving a zig at the root when its
depth is odd. The empty tree costs zero rotations. -/
def bottomUpSplayWithRotations {α : Type*} [LinearOrder α] (x : α)
    (t : BinaryTree α) : BinaryTree α × Nat :=
  let (focus, path) := bottomUpSearch x t []
  match focus with
  | .nil => (.nil, 0)
  | .node key left right => bottomUpSplayAux key left right path

/-- The tree obtained by standard bottom-up splaying. -/
def bottomUpSplay {α : Type*} [LinearOrder α] (x : α) (t : BinaryTree α) :
    BinaryTree α :=
  (bottomUpSplayWithRotations x t).1

/-- The number of single rotations performed by standard bottom-up splaying. -/
def bottomUpRotations {α : Type*} [LinearOrder α] (x : α) (t : BinaryTree α) : Nat :=
  (bottomUpSplayWithRotations x t).2

/-- The tree after the first `i` accesses of a sequence, using standard bottom-up splaying. -/
def bottomUpSplayRun {α : Type*} [LinearOrder α] (keys : Nat → α)
    (t : BinaryTree α) : Nat → BinaryTree α
  | 0 => t
  | i + 1 => bottomUpSplay (keys i) (bottomUpSplayRun keys t i)

end Cslib.Algorithms.Lean.SplayTree
