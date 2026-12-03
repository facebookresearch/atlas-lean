/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum

/-!
# Complete and almost-complete binary trees: the `Nat.clog 2` bridge

The tree definitions and bounds themselves live in `BraunTree.Basic`
(`size`, `height`, `minHeight`, `braun`, `acomplete`, `complete`, and
their height / size / logarithm bounds). This module adds only what
the sorting bounds need beyond `Basic`:

* `size1`, the number of leaves (`size1 t = size t + 1`);
* `height_acomplete`: for an almost-complete tree, the height is the
  ceiling base-2 logarithm of `size t + 1` (`Nat.clog 2 (size t + 1)`,
  the discrete form of the book's `⌈log₂ (|t| + 1)⌉`), proved from
  `Basic`'s two-sided size bounds;
* `braun_height_l_le` / `braun_height_node_eq`: the height of a Braun
  node's children, proved from `braun_height_children` in `Basic`.

Reference: T. Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026), Chapters 4 and 11.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.BraunTree.Complete

open BraunTree

variable {α : Type u}

/-- `size1`, the number of leaves: `size1 t = size t + 1`. -/
def size1 : Tree α → ℕ
  | .Leaf => 1
  | .Node l _ r => size1 l + size1 r

/-- `size1 t = size t + 1`. -/
theorem size1_size (t : Tree α) : size1 t = size t + 1 := by
  induction t with
  | Leaf => rfl
  | Node l _ r ihl ihr => simp only [size1, size, ihl, ihr]; omega

/-- The closed form for the height of an almost-complete tree:
    `height t = Nat.clog 2 (size t + 1)`. For a non-empty tree this is
    `Basic`'s `acomplete_height_log` (`height t = Nat.log2 (size t) + 1`)
    in ceiling-logarithm form, via the two-sided size bounds
    (`acomplete_size_upper`, `acomplete_size_sharp`) and the
    `Nat.clog` characterisation lemmas; the empty tree is checked
    directly. -/
theorem height_acomplete {t : Tree α} (h : acomplete t) :
    height t = Nat.clog 2 (size t + 1) := by
  by_cases hleaf : t = Tree.Leaf
  · subst hleaf
    simp
  · have hup := acomplete_size_upper h
    have hsh := acomplete_size_sharp h hleaf
    have hpos : 0 < height t := by
      cases t with
      | Leaf => exact absurd rfl hleaf
      | Node l x r => simp only [height_node]; omega
    have hle : Nat.clog 2 (size t + 1) ≤ height t := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      exact hup
    have hge : height t ≤ Nat.clog 2 (size t + 1) := by
      have hlt : height t - 1 < Nat.clog 2 (size t + 1) := by
        rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
        omega
      omega
    omega

/-- For a Braun node, the left child's height is at most the right
    child's height plus one. Proved from `braun_height_children`: the
    children's heights are equal or the left one is one greater. -/
theorem braun_height_l_le {l r : Tree α} {x : α} (hb : braun (Tree.Node l x r)) :
    height l ≤ height r + 1 := by
  rcases braun_height_children hb with h | h <;> omega

/-- For a Braun node, the height is the left child's height plus one.
    Proved from `braun_height_children`: the right child is no taller
    than the left one. -/
theorem braun_height_node_eq {l r : Tree α} {x : α} (hb : braun (Tree.Node l x r)) :
    height (Tree.Node l x r) = height l + 1 := by
  rcases braun_height_children hb with h | h <;> simp only [height_node] <;> omega

end Cslib.Algorithms.Lean.BraunTree.Complete
