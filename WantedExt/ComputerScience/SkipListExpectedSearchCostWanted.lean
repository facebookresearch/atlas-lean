/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SkipList
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open scoped ENNReal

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

/-- Expected skip-list search navigation is bounded by a universal constant times `log(n + 1)`
for any nonempty list of distinct ordered keys and any fixed query, including an absent key.
The keys, values and query are fixed before sampling jointly independent positive tower heights
with `Pr[h ≥ i] = 2⁻(i-1)` for `i ≥ 1`. Page level `i` is library level `i - 1`, where
visibility is `i - 1 < h`. The extended expectation bounds below imply finite expectations
without converting infinity to a real number. The final next-key equality test refines `lookup`
and increases expected cost by at most one.

Source: W. Pugh, *Skip Lists: A Probabilistic Alternative to Balanced Trees*, Communications
of the ACM 33(6):668–676, 1990, Figure 2, “Analysis of Expected Search Cost” and
“Number of Comparisons”, DOI: 10.1145/78973.78977. -/
theorem_wanted expected_search_navigation_cost {α β : Type*} :
    ∃ C : ℝ, 0 < C ∧
      ∀ [LinearOrder α] (keys : List (α × β))
        (nonempty : 1 ≤ keys.length)
        (ordered : keys.Pairwise fun left right => left.1 < right.1)
        (dist : PMF (Fin keys.length → ℕ))
        (positive : ∀ heights ∈ dist.support, ∀ j, 0 < heights j)
        (independent : ProbabilityTheory.iIndepFun
          (fun j heights => heights j) dist.toMeasure)
        (geometric : ∀ (j : Fin keys.length) (i : ℕ), 1 ≤ i →
          dist.toMeasure {heights | i ≤ heights j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1))
        (query : α),
        (∀ heights ∈ dist.support,
          (withSearchHeights keys heights).Valid ∧
          (withSearchHeights keys heights).abstraction = keys ∧
          (searchWithEquality query (withSearchHeights keys heights)).ret =
            lookup query (withSearchHeights keys heights)) ∧
        TimeM.expectedTime (fun heights => searchNavigation query
          (withSearchHeights keys heights)) dist ≤
            ENNReal.ofReal (C * Real.log ((keys.length : ℝ) + 1)) ∧
        TimeM.expectedTime (fun heights => searchWithEquality query
          (withSearchHeights keys heights)) dist ≤
            TimeM.expectedTime (fun heights => searchNavigation query
              (withSearchHeights keys heights)) dist + 1

end Cslib.Algorithms.Lean.SkipList
