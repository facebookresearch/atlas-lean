/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SymmetricArcDiagrams
import Mathlib.Tactic.NormNum

/-!
# Tests for symmetric arc diagrams with crossings and base triples

Membership tests for each family of diagrams, small counts by direct enumeration, and larger
counts from the recurrences, compared with the tables of Gil and Lopez.
-/

@[expose] public section

namespace MetaMathlibExtTest.SymmetricArcDiagrams

open MetaMathlibExt.ArcDiagram Finset

/-! ### Diagrams with crossings -/

-- The only crossing diagram on four nodes, `(1 3)(2 4)`, is an admissible involution.
example : (![2, 3, 0, 1] : Fin 4 → Fin 4) ∈ crossingDiagrams 4 := by
  simp only [crossingDiagrams, mem_filter, mem_univ, true_and]; decide

-- An arc between the adjacent nodes `1` and `2` is excluded.
example : (![1, 0] : Fin 2 → Fin 2) ∉ crossingDiagrams 2 := by
  simp only [crossingDiagrams, mem_filter, mem_univ, true_and]; decide

-- A three-cycle with no arc between adjacent nodes is still not an involution.
example : (![2, 0, 1] : Fin 3 → Fin 3) ∉ crossingDiagrams 3 := by
  simp only [crossingDiagrams, mem_filter, mem_univ, true_and]; decide

-- Isolated nodes are the fixed points.
example : isolatedNodes (id : Fin 3 → Fin 3) = 3 := by decide
example : isolatedNodes (![2, 3, 0, 1] : Fin 4 → Fin 4) = 0 := by decide
example : isolatedNodes (![0, 3, 2, 1] : Fin 4 → Fin 4) = 2 := by decide
example : isolatedNodes (![0, 3, 2, 1] : Fin 4 → Fin 4) ≠ 4 := by decide

-- The values `P(1,0) = P(2,0) = P(2,1) = 0` and `P(1,1) = P(2,2) = 1` by enumeration.
example : crossingCount 1 0 = 0 ∧ crossingCount 1 1 = 1 := by decide
example : crossingCount 2 0 = 0 ∧ crossingCount 2 1 = 0 ∧ crossingCount 2 2 = 1 := by decide
example : crossingCount 3 1 = 1 ∧ crossingCount 3 3 = 1 ∧ crossingCount 3 0 = 0 := by decide

-- The index range: no diagram has a negative number of isolated nodes.
example : crossingCount 3 (-1) = 0 := crossingCount_eq_zero (Or.inl (by norm_num))
example : crossingCount 2 3 = 0 := crossingCount_eq_zero (Or.inr (by norm_num))

-- Row `n = 4` of the table, `1, 0, 3, 0, 1`, from Theorem 3.2.
example : crossingCount 4 0 = 1 := by
  have h := crossingCount_recurrence 4 (by norm_num) 0
  have h1 : crossingCount 3 1 = 1 := by decide
  have h2 : crossingCount 2 0 = 0 := by decide
  have h3 : crossingCount 3 (-1) = 0 := crossingCount_eq_zero (Or.inl (by norm_num))
  norm_num [h1, h2, h3] at h
  exact_mod_cast h

example : crossingCount 4 2 = 3 := by
  have h := crossingCount_recurrence 4 (by norm_num) 2
  have h1 : crossingCount 3 3 = 1 := by decide
  have h2 : crossingCount 3 1 = 1 := by decide
  have h3 : crossingCount 2 2 = 1 := by decide
  norm_num [h1, h2, h3] at h
  exact_mod_cast h

example : crossingCount 4 1 = 0 := by
  have h := crossingCount_recurrence 4 (by norm_num) 1
  have h1 : crossingCount 3 2 = 0 := by decide
  have h2 : crossingCount 3 0 = 0 := by decide
  have h3 : crossingCount 2 1 = 0 := by decide
  norm_num [h1, h2, h3] at h
  exact_mod_cast h

-- The totals `P_1, P_2, P_3 = 1, 1, 2`.
example : crossingTotal 1 = 1 ∧ crossingTotal 2 = 1 := by decide
example : crossingTotal 3 = 2 := by
  rw [crossingTotal_eq_sum]
  simp only [sum_range_succ, sum_range_zero]
  decide

/-! ### Symmetric diagrams with crossings -/

-- The arc joining the end nodes, with isolated middle nodes, is symmetric.
example : (![3, 1, 2, 0] : Fin 4 → Fin 4) ∈ symmetricCrossingDiagrams 4 := by
  simp only [symmetricCrossingDiagrams, crossingDiagrams, mem_filter, mem_univ, true_and]
  decide

-- The crossing diagram `(1 3)(2 4)` is symmetric.
example : (![2, 3, 0, 1] : Fin 4 → Fin 4) ∈ symmetricCrossingDiagrams 4 := by
  simp only [symmetricCrossingDiagrams, crossingDiagrams, mem_filter, mem_univ, true_and]
  decide

-- The arc `(1 3)` with isolated nodes `2, 4` is admissible but not symmetric.
example : (![2, 1, 0, 3] : Fin 4 → Fin 4) ∉ symmetricCrossingDiagrams 4 := by
  simp only [symmetricCrossingDiagrams, crossingDiagrams, mem_filter, mem_univ, true_and]
  decide

example : symmetricCrossingCount 2 0 = 0 ∧ symmetricCrossingCount 2 2 = 1 := by decide
example : symmetricCrossingCount 3 1 = 1 ∧ symmetricCrossingCount 3 3 = 1 := by decide
example : symmetricCrossingCount 2 1 = 0 := by decide
example : symmetricCrossingCount 5 (-2) = 0 :=
  symmetricCrossingCount_eq_zero (Or.inl (by norm_num))

-- The first entry of row `n = 3` of the even table, `Q(6,0) = 3`, from Theorem 3.4.
example : symmetricCrossingCount 6 0 = 3 := by
  have h := symmetricCrossingCount_even 3 le_rfl 0
  have h1 : symmetricCrossingCount 4 2 = 1 := by decide
  have h2 : symmetricCrossingCount 4 0 = 1 := by decide
  have h3 : symmetricCrossingCount 4 (-2) = 0 :=
    symmetricCrossingCount_eq_zero (Or.inl (by norm_num))
  have h4 : symmetricCrossingCount 2 0 = 0 := by decide
  norm_num [h1, h2, h3, h4] at h
  exact_mod_cast h

-- `Q_1 = Q_2 = 1`, then `Q_3 = Q_2 + Q_1 = 2` by equation (3.3).
example : symmetricCrossingTotal 1 = 1 ∧ symmetricCrossingTotal 2 = 1 := by decide
example : symmetricCrossingTotal 3 = 2 := by
  have h := symmetricCrossingTotal_odd 1 le_rfl
  have h1 : symmetricCrossingTotal 1 = 1 := by decide
  have h2 : symmetricCrossingTotal 2 = 1 := by decide
  norm_num [h1, h2] at h
  exact h
example : symmetricCrossingTotal 3 ≠ 3 := by decide

-- `Q_4 = 3`, while `P_4 = 5`.
example : symmetricCrossingTotal 4 = 3 := by decide

/-! ### Diagrams of Bell type -/

/-- **Eight-node partition with four blocks.** The partition `1368 | 2 | 47 | 5` of the nodes
`1, …, 8`, as the relation of equal block labels `0, 1, 0, 2, 3, 0, 2, 0` on `Fin 8`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (the example with four arc-connected components). -/
def example8 : Fin 8 → Fin 8 → Bool := fun i j =>
  decide ((![0, 1, 0, 2, 3, 0, 2, 0] : Fin 8 → ℕ) i = (![0, 1, 0, 2, 3, 0, 2, 0] : Fin 8 → ℕ) j)

-- It has no block with two adjacent nodes and four blocks, and it is not symmetric:
-- its complement is `1368 | 25 | 4 | 7`.
example : example8 ∈ bellDiagrams 8 := by
  simp only [bellDiagrams, mem_filter, mem_univ, true_and]; decide
example : (blocks example8).card = 4 := by decide

-- The blocks `1368` and `47` are classes (nodes `0, 2, 5, 7` and `3, 6` of `Fin 8`); the
-- mirror `25` of `47` and a proper part of `1368` are not.
example : ({0, 2, 5, 7} : Finset (Fin 8)) ∈ blocks example8 := by decide
example : ({3, 6} : Finset (Fin 8)) ∈ blocks example8 := by decide
example : ({1, 4} : Finset (Fin 8)) ∉ blocks example8 := by decide
example : ({0, 2, 5} : Finset (Fin 8)) ∉ blocks example8 := by decide
example : example8 ∉ symmetricBellDiagrams 8 := by
  simp only [symmetricBellDiagrams, bellDiagrams, mem_filter, mem_univ, true_and]; decide

/-- **Odd and even nodes of a five-node diagram.** The partition of `Fin 5` into the nodes of
even and of odd value, as the relation `i % 2 = j % 2`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (`A(n,1) = 1`). -/
def parity5 : Fin 5 → Fin 5 → Bool := fun i j => decide ((i : ℕ) % 2 = (j : ℕ) % 2)

example : parity5 ∈ symmetricBellDiagrams 5 := by
  simp only [symmetricBellDiagrams, bellDiagrams, mem_filter, mem_univ, true_and]; decide
example : (blocks parity5).card = 2 := by decide

-- The single block `{1, 2}` holds two adjacent nodes.
example : (fun _ _ => true : Fin 2 → Fin 2 → Bool) ∉ bellDiagrams 2 := by
  simp only [bellDiagrams, mem_filter, mem_univ, true_and]; decide

-- The discrete partition of `Fin 3` has three blocks; the full relation has one.
example : (blocks (fun i j : Fin 3 => decide (i = j))).card = 3 := by decide
example : (blocks (fun _ _ : Fin 3 => true)).card = 1 := by decide

-- Boundary values: `A(1,0) = 1`, `A(n,0) = 0`, `A(n,1) = 1`, `A(n,n-1) = 1`,
-- `A(n,n-2) = ⌊(n-1)/2⌋`.
example : symmetricBellCount 1 0 = 1 := by decide
example : symmetricBellCount 4 0 = 0 := symmetricBellCount_zero 4 (by norm_num)
example : symmetricBellCount 6 1 = 1 := symmetricBellCount_one 6 (by norm_num)
example : symmetricBellCount 5 4 = 1 := by
  simpa using symmetricBellCount_sub_one 5 (by norm_num)
example : symmetricBellCount 7 5 = 3 := by
  simpa using symmetricBellCount_sub_two 7 (by norm_num)
example : symmetricBellCount 3 3 = 0 := symmetricBellCount_eq_zero (by norm_num) (Or.inr le_rfl)
example : symmetricBellCount 3 (-1) = 0 :=
  symmetricBellCount_eq_zero (by norm_num) (Or.inl (by norm_num))

-- Row `n = 5` of the triangle, `0, 1, 3, 2, 1`: the entry `A(5,2) = 3` from Theorem 5.1.
example : symmetricBellCount 5 2 = 3 := by
  have h := symmetricBellCount_recurrence 5 (by norm_num) 2
  have h1 : symmetricBellCount 3 2 = 1 := by simpa using symmetricBellCount_sub_one 3 (by norm_num)
  have h2 : symmetricBellCount 3 1 = 1 := symmetricBellCount_one 3 (by norm_num)
  have h3 : symmetricBellCount 3 0 = 0 := symmetricBellCount_zero 3 (by norm_num)
  norm_num [h1, h2, h3] at h
  exact_mod_cast h

-- `A_3 = 0 + 1 + 1 = 2`.
example : symmetricBellTotal 3 = 2 := by
  rw [symmetricBellTotal_eq_sum 3 (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [symmetricBellCount_zero 3 (by norm_num), symmetricBellCount_one 3 (by norm_num),
    show symmetricBellCount 3 2 = 1 by simpa using symmetricBellCount_sub_one 3 (by norm_num)]

end MetaMathlibExtTest.SymmetricArcDiagrams
