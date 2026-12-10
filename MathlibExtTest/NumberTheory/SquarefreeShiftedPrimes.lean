/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SquarefreeShiftedPrimes

example : {p : ℕ | p.Prime ∧ Squarefree (p + 1)}.Infinite := by
  simpa only [one_mul] using
    Nat.infinite_setOfPred_prime_and_squarefree_linear 1 1 Nat.one_pos Nat.one_pos (Nat.coprime_one_left 1)

example : Nat.Prime 5 ∧ Squarefree (5 + 1 : ℕ) := by
  refine ⟨by decide, ?_⟩
  change Squarefree (2 * 3 : ℕ)
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).2
    ⟨Nat.prime_two.prime.squarefree, (by decide : Nat.Prime 3).prime.squarefree⟩

example : Nat.Prime 7 ∧ Squarefree (5 * 7 + 3 : ℕ) := by
  refine ⟨by decide, ?_⟩
  change Squarefree (2 * 19 : ℕ)
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 19)).2
    ⟨Nat.prime_two.prime.squarefree, (by decide : Nat.Prime 19).prime.squarefree⟩

example : Nat.Prime 3 ∧ ¬Squarefree (3 + 1 : ℕ) := by decide

example (p : ℕ) : ¬Squarefree (4 * p + 4) := by
  intro hp
  exact Nat.squarefree_iff_prime_squarefree.mp hp 2 Nat.prime_two ⟨p + 1, by omega⟩
