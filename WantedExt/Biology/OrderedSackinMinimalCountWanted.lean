/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card

@[expose] public section

namespace WantedExt.Biology.OrderedSackinMinimalCountWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- The Sackin index of an ordered binary tree (a `PlaneTree Unit`, whose children carry a
left-to-right order): the sum of the depths of its leaves, depth counting edges from the root.
A leaf alone has index `0`; at an inner vertex every leaf of each child is one edge deeper, so the
index is the sum of the children's indices plus the number of leaves. -/
def planeSackinIndex : PlaneTree Unit → ℕ
  | .leaf _ => 0
  | .node l r => planeSackinIndex l + planeSackinIndex r + l.leaves.card + r.leaves.card

/-- **Number of ordered binary trees with minimal Sackin index.** For `n ≥ 2` and
`k = ⌈log₂ n⌉` (`Nat.clog 2 n`), the number of ordered binary trees with `n` leaves whose Sackin
index is minimal among binary trees with `n` leaves is `(2^(k-1)).choose (n - 2^(k-1))`. Two
ordered trees are the same when a root-preserving isomorphism also preserves the left-to-right
order of children, which is equality of `PlaneTree Unit` values, and the Sackin index of an
ordered tree is that of its underlying rooted tree.

Source: M. Fischer, "Extremal values of the Sackin tree balance index", Annals of
Combinatorics 25 (2021), 515–541, Section 2 (ordered trees) and Section 4.3, Theorem 7,
https://doi.org/10.1007/s00026-021-00539-2 (also arXiv:1801.10418v6). -/
public theorem_wanted card_planeSackinIndex_minimizers (n : ℕ) (hn : 2 ≤ n) :
    Set.ncard {t : PlaneTree Unit | t.leaves.card = n ∧
      ∀ u : PlaneTree Unit, u.leaves.card = n → planeSackinIndex t ≤ planeSackinIndex u} =
      (2 ^ (Nat.clog 2 n - 1)).choose (n - 2 ^ (Nat.clog 2 n - 1))

end WantedExt.Biology.OrderedSackinMinimalCountWanted
