/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Fixed-size arrays for the implementation models: complete binary trees indexed from the
least significant bit, so that the kernel can build and read a large table. Reads and writes
have array semantics below the size; callers check the bound.
-/

namespace Rfc7541.Huffman

/-- A complete binary tree holding `2 ^ depth` values. -/
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

namespace BTree

variable {α : Type}

/-- `2 ^ depth` copies of `v`. -/
def replicate (v : α) : Nat → BTree α
  | 0 => .leaf v
  | d + 1 => .node (replicate v d) (replicate v d)

/-- The value at index `i`. -/
def get : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

/-- Replaces the value at index `i` by `f` of it. -/
def modify : BTree α → Nat → (α → α) → BTree α
  | .leaf v, _, f => .leaf (f v)
  | .node l r, i, f => if i % 2 = 0 then .node (l.modify (i / 2) f) r else .node l (r.modify (i / 2) f)

/-- Replaces the value at index `i` by `v`. -/
def set (t : BTree α) (i : Nat) (v : α) : BTree α := t.modify i fun _ => v

/-- The first `n` values, in index order. -/
def toList (t : BTree α) (n : Nat) : List α := (List.range n).map t.get

end BTree

end Rfc7541.Huffman
