/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SkipListSearchCost
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open scoped ENNReal

namespace Cslib.Algorithms.Lean.SkipList

/-- Expected skip-list search navigation is bounded by a universal constant times `log(n + 1)`
for any nonempty list of distinct ordered keys and any fixed query, including an absent key.
The keys, values and query are fixed before sampling jointly independent positive tower heights
with `Pr[h ≥ i] = 2⁻(i-1)` for `i ≥ 1`. Page level `i` is library level `i - 1`, where
visibility is `i - 1 < h`. For every height assignment in the support, the list built from
these heights is valid, its abstraction is the key-value list, and the costed search with its
final next-key equality test returns `lookup`'s value; that test increases the expected cost by at
most one. The bounds are stated for extended-real expectations.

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
