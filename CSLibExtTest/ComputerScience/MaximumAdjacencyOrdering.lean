/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MaximumAdjacencyOrdering
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for pendent pairs from maximum adjacency orderings

On three vertices with symmetric nonnegative weights, the identity ordering is maximum
adjacency with pendent pair `(1, 2)`. The last singleton has cut value `7` while the
separating set `{0, 2}` has cut value `9`, so the minimum-cut conclusion holds strictly
and both parts of the statement are exercised on a non-degenerate instance.
-/

set_option autoImplicit false

namespace CSLibExtTest.ComputerScience.MaximumAdjacencyOrdering

open Finset
open Cslib.Algorithms.Lean.Graph (IsMaximumAdjacencyOrdering
  isMaximumAdjacencyOrdering_cutCapacity_iff isMaximumAdjacencyOrdering_pendentPair)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (cutCapacity cutCapacity_singleton)

/-- Weight table for the three-vertex test graph. -/
private def wTable : ℕ → ℕ → ℝ
  | 0, 1 => 5
  | 1, 0 => 5
  | 0, 2 => 3
  | 2, 0 => 3
  | 1, 2 => 4
  | 2, 1 => 4
  | _, _ => 0

/-- Symmetric nonnegative weights on three vertices. -/
private def w (u v : Fin (1 + 2)) : ℝ := wTable u.val v.val

/-- The test weights are symmetric. -/
private theorem w_symm (u v : Fin (1 + 2)) : w u v = w v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- The test weights are nonnegative. -/
private theorem w_nonneg (u v : Fin (1 + 2)) : 0 ≤ w u v := by
  fin_cases u <;> fin_cases v <;> norm_num [w, wTable]

/-- The identity ordering on three vertices. -/
private def testOrder : Fin (1 + 2) ≃ Fin (1 + 2) := Equiv.refl _

/-- The identity ordering is maximum adjacency with pendent pair `(1, 2)`: vertex `1`
attaches to `{0}` with weight `5`, beating vertex `2` with weight `3`. -/
private theorem testMA :
    IsMaximumAdjacencyOrdering (cutCapacity w) testOrder (1, 2) := by
  rw [isMaximumAdjacencyOrdering_cutCapacity_iff w_symm w_nonneg]
  constructor
  · decide
  · intro i j hij
    fin_cases i <;> fin_cases j
    · change (let P := (univ.filter (· < (0 : Fin (1 + 2)))).image testOrder
        (∑ v ∈ P, w 0 v) ≤ ∑ v ∈ P, w 0 v)
      simp
    · change (let P := (univ.filter (· < (0 : Fin (1 + 2)))).image testOrder
        (∑ v ∈ P, w 1 v) ≤ ∑ v ∈ P, w 0 v)
      simp
    · change (let P := (univ.filter (· < (0 : Fin (1 + 2)))).image testOrder
        (∑ v ∈ P, w 2 v) ≤ ∑ v ∈ P, w 0 v)
      simp
    · exact absurd hij (by decide)
    · change (let P := (univ.filter (· < (1 : Fin (1 + 2)))).image testOrder
        (∑ v ∈ P, w 1 v) ≤ ∑ v ∈ P, w 1 v)
      have hP1 : (univ.filter (· < (1 : Fin (1 + 2)))).image testOrder = {0} := by decide
      simp [hP1, w, wTable]
    · change (let P := (univ.filter (· < (1 : Fin (1 + 2)))).image testOrder
        (∑ v ∈ P, w 2 v) ≤ ∑ v ∈ P, w 1 v)
      have hP1 : (univ.filter (· < (1 : Fin (1 + 2)))).image testOrder = {0} := by decide
      simp only [hP1, sum_singleton, w, wTable]
      norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · change (let P := (univ.filter (· < (2 : Fin (1 + 2)))).image testOrder
        (∑ v ∈ P, w 2 v) ≤ ∑ v ∈ P, w 2 v)
      have hP2 : (univ.filter (· < (2 : Fin (1 + 2)))).image testOrder = {0, 1} := by decide
      simp [hP2]

/-- The pendent vertices are distinct. -/
example : (1 : Fin (1 + 2)) ≠ 2 :=
  (isMaximumAdjacencyOrdering_pendentPair (cutCapacity w) testOrder (1, 2) testMA).1

/-- The last singleton has cut value `7`. -/
example : cutCapacity w {2} = 7 := by
  rw [cutCapacity_singleton]
  have hU : univ \ ({2} : Finset (Fin (1 + 2))) = {0, 1} := by decide
  rw [hU, sum_insert (by decide : (0 : Fin (1 + 2)) ∉ ({1} : Finset (Fin (1 + 2)))),
    sum_singleton]
  norm_num [w, wTable]

/-- The separating set `{0, 2}` has cut value `9`. -/
example : cutCapacity w {0, 2} = 9 := by
  have hU : univ \ ({0, 2} : Finset (Fin (1 + 2))) = {1} := by decide
  simp only [cutCapacity, hU,
    sum_insert (by decide : (0 : Fin (1 + 2)) ∉ ({2} : Finset (Fin (1 + 2)))),
    sum_singleton]
  norm_num [w, wTable]

/-- The last singleton minimizes the cut over separating sets. -/
example : cutCapacity w {2} ≤ cutCapacity w {0, 2} :=
  (isMaximumAdjacencyOrdering_pendentPair (cutCapacity w) testOrder (1, 2) testMA).2 {0, 2}
    (by decide) (by decide)

end CSLibExtTest.ComputerScience.MaximumAdjacencyOrdering
