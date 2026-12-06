/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.PositionalColoredSeparablePermutations

open MetaMathlibExt

private def has321 {n : ℕ} (f : Fin n → Fin n) :=
  ∃ a b c, a < b ∧ b < c ∧ f c < f b ∧ f b < f a

private def has2413 {n : ℕ} (f : Fin n → Fin n) :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ f c < f a ∧ f a < f d ∧ f d < f b

private def has3142 {n : ℕ} (f : Fin n → Fin n) :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ f b < f d ∧ f d < f a ∧ f a < f c

-- Each forbidden permutation witnesses only its own pattern, not either of the other two.
example : let f : Fin 3 → Fin 3 := ![2, 1, 0]
    has321 f ∧ ¬ has2413 f ∧ ¬ has3142 f := by
  dsimp [has321, has2413, has3142]; decide

example : let f : Fin 4 → Fin 4 := ![1, 3, 0, 2]
    ¬ has321 f ∧ has2413 f ∧ ¬ has3142 f := by
  dsimp [has321, has2413, has3142]; decide

example : let f : Fin 4 → Fin 4 := ![2, 0, 3, 1]
    ¬ has321 f ∧ ¬ has2413 f ∧ has3142 f := by
  dsimp [has321, has2413, has3142]; decide

-- A nontrivial rotation followed by a singleton remains an avoider.
example : let f : Fin 4 → Fin 4 := ![2, 0, 1, 3]
    ¬ has321 f ∧ ¬ has2413 f ∧ ¬ has3142 f := by
  dsimp [has321, has2413, has3142]; decide

-- The empty composition and empty permutation are both counted.
example : Nat.card {σ : Equiv.Perm (Fin 0) // ¬ has321 σ ∧ ¬ has2413 σ ∧ ¬ has3142 σ} = 1 :=
  (even_eq_card_separable_321_avoiding 0).symm.trans (positionalColoredCompositionCount_zero 2 0)
