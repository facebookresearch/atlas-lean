/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Perm
import MathlibExt.Combinatorics.Enumerative.Avoid3214123PositionZero

namespace MathlibExt.Combinatorics.Enumerative.Avoid3214123PositionZero

open OddFibonacciWanted

-- The only possibilities are [1, 0, 2] and [2, 0, 1]. Both avoid 321 and 4123.
-- Count exhaustively by the inequalities at all triples and quadruples of positions.
example : Nat.card {σ : Equiv.Perm (Fin 3) //
    ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123 ∧ σ 1 = 0} = 2 := by
  simp only [hasPattern_pat321_iff, hasPattern_pat4123_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

-- The standardized one-element suffix has exactly one possible order.
example : Nat.card {σ : Equiv.Perm (Fin 1) //
    ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} = 1 := by
  simp only [hasPattern_pat321_iff, hasPattern_pat4123_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

-- At length four, [3, 0, 2, 1] and [3, 0, 1, 2] are excluded by different patterns.
-- The other four permutations with zero in the second slot all survive.
example : Nat.card {σ : Equiv.Perm (Fin 4) //
    ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123 ∧ σ 1 = 0} = 4 := by
  simp only [hasPattern_pat321_iff, hasPattern_pat4123_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

-- Both orders of the two-element suffix avoid both patterns.
example : Nat.card {σ : Equiv.Perm (Fin 2) //
    ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} = 2 := by
  simp only [hasPattern_pat321_iff, hasPattern_pat4123_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

example : Nat.card {σ : Equiv.Perm (Fin 3) //
    ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123 ∧ σ 1 = 0} =
    2 * Nat.card {σ : Equiv.Perm (Fin 1) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} :=
  card_avoid_321_4123_pos_zero 3 (by decide) 1 (by decide)

end MathlibExt.Combinatorics.Enumerative.Avoid3214123PositionZero
