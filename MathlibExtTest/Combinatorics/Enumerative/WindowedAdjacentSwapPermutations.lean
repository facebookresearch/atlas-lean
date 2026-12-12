/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WindowedAdjacentSwapPermutations
import Mathlib.Logic.Equiv.Basic

open MetaMathlibExt

-- Only {1,4} has gap greater than two; for gap three, {1,3} and {2,4} survive.
example : restrictedCombinationCount {1, 2} 4 2 = 1 := by decide
example : restrictedCombinationCount {1, 3} 4 2 = 2 := by decide

-- Zero, one, and a gap beyond the board leave the same three nonconsecutive pairs.
example : restrictedCombinationCount {1, 0} 4 2 = 3 := by decide
example : restrictedCombinationCount {1, 1} 4 2 = 3 := by decide
example : restrictedCombinationCount {1, 6} 4 2 = 3 := by decide

private def swapEnds : Equiv.Perm (Fin 5) := (Equiv.swap 0 1).trans (Equiv.swap 3 4)

-- The concrete permutation [1,0,2,4,3] is counted for q=2, but not for q=3.
example : (∀ i : Fin 5, (swapEnds i : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ swapEnds i + 1) ∧
    excedanceCount 5 swapEnds = 2 := by decide

example : ∀ a < 4, ∀ i j : Fin 5, a ≤ (i : ℕ) → (i : ℕ) < a + 2 →
    a ≤ (j : ℕ) → (j : ℕ) < a + 2 → (swapEnds i : ℕ) ≤ swapEnds j + 2 := by
  have h : ∀ (a : Fin 4) (i j : Fin 5), (a : ℕ) ≤ (i : ℕ) → (i : ℕ) < (a : ℕ) + 2 →
      (a : ℕ) ≤ (j : ℕ) → (j : ℕ) < (a : ℕ) + 2 → (swapEnds i : ℕ) ≤ swapEnds j + 2 := by
    decide
  intro a ha
  exact h ⟨a, ha⟩

example : ¬ (swapEnds (3 : Fin 5) : ℕ) ≤ swapEnds (1 : Fin 5) + 3 := by decide

-- Check the public theorem against the independently evaluated q=3 count.
example : Nat.card {π : Equiv.Perm (Fin 5) //
    (∀ i : Fin 5, (π i : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ π i + 1) ∧
    (∀ a < 3, ∀ i j : Fin 5, a ≤ (i : ℕ) → (i : ℕ) < a + 3 →
      a ≤ (j : ℕ) → (j : ℕ) < a + 3 → (π i : ℕ) ≤ π j + 3) ∧ excedanceCount 5 π = 2} = 2 :=
  (restrictedCombinationCount_one_q_eq_card_windowedAdjacentSwapPerms (q := 3) (n := 4)
    (k := 2)).symm.trans (by decide)
