/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Tree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Array
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Sorting

/-!
# Joint array / priority-queue tests

Both APIs are used on the same `BinaryTree` values, which is possible
because they share the `BinaryTree` carrier from `BraunTree.Basic`: trees
built by the priority queue (`heapOfA`) are read through the array
API (`list`, `lookup1`), and trees built by the array API
(`BraunArray.ofList`) satisfy the queue API's `braun` / numNodes contracts.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BraunTree.JointTests

open BraunTree
open BinaryTree
open BraunTree.Sorting

/-- A queue-built tree is a `braun` heap. -/
example (xs : List ℕ) : braun (heapOfA xs) ∧ CartesianTree.HeapOrdered (heapOfA xs) :=
  ⟨braun_heapOfA xs, heap_heapOfA xs⟩

/-- Reading a queue-built tree through the array API sees every
    element: `list` has the input length. -/
example (xs : List ℕ) : (list (heapOfA xs)).length = xs.length := by
  rw [list_length, size_heapOfA]

/-- The array lookup at index 1 of a queue-built tree is the minimum. -/
example : lookup1 1 (heapOfA [3, 1, 2]) = some 1 := by decide

/-- An array-built tree is `braun` and has the input numNodes. -/
example (xs : List ℕ) :
    braun (BraunArray.ofList xs).tree ∧ numNodes (BraunArray.ofList xs).tree = xs.length :=
  ⟨ofList_braun xs, ofList_size xs⟩

/-- The array ADT round-trips a list through the shared carrier. -/
example : (BraunArray.ofList [3, 1, 2]).toList = [3, 1, 2] :=
  BraunArray.ofList_toList _

end Cslib.Algorithms.Lean.BraunTree.JointTests
