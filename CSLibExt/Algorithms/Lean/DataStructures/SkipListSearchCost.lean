/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import CSLibExt.Algorithms.Lean.DataStructures.SkipList

/-!
# Costed skip-list search

Skip-list search instrumented with `TimeM ℕ`: visible forward hops, one-level drops and the
final next-key equality test. Used by the expected-cost statement for random tower heights.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SkipList

/-- Assign sampled heights to fixed key-value pairs in bottom-level order. -/
public def withSearchHeights {α β : Type*} (keys : List (α × β))
    (heights : Fin keys.length → ℕ) : SkipList α β :=
  ⟨List.ofFn fun i => ⟨(keys.get i).1, (keys.get i).2, heights i⟩⟩

/-- Count visible forward hops, carrying the existing search window between levels. -/
public def searchForwardHops {α β : Type*} [LinearOrder α] (key : α) :
    List ℕ → List (Entry α β) → ℕ
  | [], _ => 0
  | index :: indices, entries =>
      ((entries.takeWhile fun entry => decide (entry.key < key)).filter
        fun entry => decide (index < entry.height)).length +
      searchForwardHops key indices (advanceAtLevel key index entries)

/-- Navigation starts at the header on level `H - 1`. It counts visible forward hops and
the `H - 1` one-level drops, where `H` is the maximum height. List inspections are uncharged. -/
public def searchNavigation {α β : Type*} [LinearOrder α] (key : α)
    (list : SkipList α β) : TimeM ℕ (List (Entry α β)) :=
  let height := list.entries.foldl (fun result entry => max result entry.height) 0
  { ret := searchWindow key list
    time := searchForwardHops key (List.range height).reverse list.entries + (height - 1) }

/-- Inspect only the next bottom-level key for equality; an empty window needs no test. -/
public def searchWithEquality {α β : Type*} [LinearOrder α] (key : α)
    (list : SkipList α β) : TimeM ℕ (Option β) :=
  let navigation := searchNavigation key list
  { ret := match navigation.ret with
      | [] => none
      | entry :: _ => if entry.key = key then some entry.value else none
    time := navigation.time + if navigation.ret.isEmpty then 0 else 1 }

end Cslib.Algorithms.Lean.SkipList
