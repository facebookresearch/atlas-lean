/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Priority_Queue_Braun/Sorting_Braun.thy` (Archive of Formal Proofs, entry
`Priority_Queue_Braun`, https://www.isa-afp.org/entries/Priority_Queue_Braun.html):
Copyright (c) Tobias Nipkow and Thomas Sewell. All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Tobias Nipkow, Thomas Sewell
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Sorting

/-!
# Sorting regression tests

Concrete computations for the two sorting algorithms
(`BraunTree.Sorting`): `heapOfA` / `listOfA` via `mergeHeaps`,
`heapify` / `heapOfB` / `listOfB'` via `delMin`, and the `shuffle100`
test input (sortedness and multiset via the general theorems, since
the well-founded-recursive functions do not reduce in the kernel).
The `shuffle100` sequence is reproduced verbatim from
`Sorting_Braun.thy` (see the attribution above); the `shuffle100`
examples mirror that theory's `value` outputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BraunTree.SortingTests

open BraunTree
open BraunTree.Sorting

/-- Algorithm A sorts `[3, 1, 2]`. -/
example : listOfA (heapOfA [3, 1, 2]) = [1, 2, 3] := by
  simp [listOfA, heapOfA, insert, mergeHeaps]

/-- Algorithm B extraction from an Algorithm A heap sorts `[3, 1, 2]` (via `sorted_listOfB`). -/
example : (listOfB' (heapOfA [3, 1, 2])).Pairwise (· ≤ ·) :=
  sorted_listOfB _ (braun_heapOfA _) (heap_heapOfA _)

/-- Algorithm B extraction from an Algorithm A heap preserves the
    multiset of `[3, 1, 2]` (via `mset_listOfB`). -/
example : ((listOfB' (heapOfA [3, 1, 2]) : List Nat) : Multiset Nat) =
    ([3, 1, 2] : Multiset Nat) := by
  rw [mset_listOfB _ (braun_heapOfA _), mset_heapOfA]

/-- Algorithm A sorts `[2, 1, 2]` (duplicate keys). -/
example : listOfA (heapOfA [2, 1, 2]) = [1, 2, 2] := by
  simp [listOfA, heapOfA, insert, mergeHeaps]

/-- Algorithm B sorts `[2, 1, 2]` end to end (duplicate keys). -/
example : listOfB' (heapOfB [2, 1, 2]) = [1, 2, 2] := by
  simp [listOfB', listOfB, heapOfB, heapify, delMin, delLeft, siftDown]

/-- Algorithm B sorts `[2, 1, 2]` (via `sorted_listOfB`). -/
example : (listOfB' (heapOfB [2, 1, 2])).Pairwise (· ≤ ·) :=
  sorted_listOfB _ (braun_heapify (le_refl _)) (heap_heapify (le_refl _))

/-- `heapify` on `[5, 1, 4, 2]` with `n = 3` leaves `[2]`. -/
example : (heapify 3 [5, 1, 4, 2]).2 = [2] :=
  heapify_snd 3 _ (by decide)

/-- The `heapify` heap has the first three elements. -/
example : msetTree (heapify 3 [5, 1, 4, 2]).1 = ({1, 5, 4} : Multiset ℕ) := by
  simp [heapify, siftDown, msetTree]

/-- Sorting's `mergeHeaps` on two singletons (a concrete computation). -/
example : mergeHeaps (Tree.Node Tree.Leaf 0 Tree.Leaf)
    (Tree.Node Tree.Leaf 0 Tree.Leaf) =
    Tree.Node Tree.Leaf 0
      (Tree.Node Tree.Leaf 0 Tree.Leaf) := by
  simp [mergeHeaps]

/-- `mergeHeaps` with the empty tree. -/
example : mergeHeaps (Tree.Leaf : Tree ℕ)
    (Tree.Node Tree.Leaf 2 Tree.Leaf) =
    Tree.Node Tree.Leaf 2 Tree.Leaf := by
  simp [mergeHeaps]

/-- The `shuffle100` test input: a permutation of `0..99`. -/
def shuffle100 : List Nat :=
  [50, 7, 77, 15, 42, 82, 87, 68, 69, 29, 43, 24, 84, 12, 35, 30, 95, 45, 14, 47,
   54, 66, 96, 71, 98, 4, 22, 0, 92, 86, 34, 33, 57, 91, 20, 13, 64, 73, 70, 8,
   85, 40, 16, 18, 81, 99, 63, 41, 56, 72, 79, 48, 78, 52, 25, 49, 65, 90, 26, 76,
   3, 59, 74, 58, 46, 38, 61, 94, 75, 11, 88, 31, 53, 17, 44, 89, 39, 93, 62, 5,
   1, 21, 6, 55, 83, 28, 37, 60, 19, 67, 23, 97, 51, 10, 27, 32, 2, 36, 9, 80]

/-- Algorithm A sorts `shuffle100` (via `sorted_listOfA`). -/
example : (listOfA (heapOfA shuffle100)).Pairwise (· ≤ ·) :=
  sorted_listOfA _ (heap_heapOfA _)

/-- Algorithm A preserves the multiset of `shuffle100` (via `msetA`). -/
example : ((listOfA (heapOfA shuffle100) : List Nat) : Multiset Nat) =
    (shuffle100 : Multiset Nat) :=
  msetA shuffle100

/-- Algorithm B sorts `shuffle100` (via `sorted_listOfB`). -/
example : (listOfB' (heapOfB shuffle100)).Pairwise (· ≤ ·) :=
  sorted_listOfB _ (braun_heapify (le_refl _)) (heap_heapify (le_refl _))

/-- Algorithm B preserves the multiset of `shuffle100` (via `msetB`). -/
example : ((listOfB' (heapOfB shuffle100) : List Nat) : Multiset Nat) =
    (shuffle100 : Multiset Nat) :=
  msetB shuffle100

end Cslib.Algorithms.Lean.BraunTree.SortingTests
