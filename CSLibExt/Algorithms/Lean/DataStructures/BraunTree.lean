/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Splice
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Array
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.FlexibleArray
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.OfList
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.ToList
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Size
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Balance

/-!
# Braun trees and arrays via Braun trees

Braun trees, the array and flexible-array ADTs built on them,
linear-time conversions between lists and Braun trees, and their
running-time bounds. Import the submodules separately when only one
API is needed.

Module map:

* `BraunTree.Basic` — the `BinaryTree` carrier, `numNodes` / `height` /
  `minHeight`, `braun` / `acomplete` / `complete`, and the height /
  size / logarithm bounds.
* `BraunTree.Splice` — list interleaving (`List.interleave`) and its cost.
* `BraunTree.Array` — the array implementation on Braun trees
  (`list`, `lookup1`, `update1`, `adds`, `ofList`), the `BraunArray` ADT,
  tries, the Braun-indices characterisation, and the §11.3.2
  running-time bounds.
* `BraunTree.FlexibleArray` — `del_hi` / `add_lo` / `flexMerge` /
  `del_lo`, the flexible-array operations, `del_lo2`, and the §11.4
  running-time bounds.
* `BraunTree.OfList` — `take_nths`, `braun_list`, `nodes`, `brauns`
  (level-by-level construction and its correctness), and its
  running-time bound.
* `BraunTree.ToList` — `list_fast_rec` / `list_fast`
  (breadth-first traversal) and `Tlist_fast_rec` (its running-time
  bound).
* `BraunTree.Size` — `diff` / `size_fast` (fast size), `braun_of`,
  `braun_of_naive` (naive construction), and the running time of
  `size_fast`.
* `BraunTree.Balance` — `bal` (balanced-tree construction, with the
  almost-completeness result) and its linear running time.

The Ω(n lg n) lower bound for `array` (§7.3's Θ(n lg n) claim) is
not formalised; only the O(n lg n) upper bound (`Tadds_le_array`)
is proved. The `T*` counters measure calls of their respective
functions, not total runtime; see each module for its cost model.

## Reference

Tobias Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026). The same
development is formalised in Isabelle in the Isabelle
distribution's `HOL-Data_Structures` theories (`Braun_Tree.thy`,
`Array_Braun.thy`, `Array_Specs.thy`, `Balance.thy`).
-/
