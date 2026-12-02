/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA357506.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA357506

open OpenConjectures.NumberTheory.AperySums

example : aperyZetaTwo 0 = 1 := by decide
example : aperyZetaTwo 1 = 3 := by decide
example : aperyZetaTwo 2 = 19 := by decide
example : aperyZetaThree 0 = 1 := by decide
example : aperyZetaThree 1 = 5 := by decide
example : aperyZetaThree 2 = 73 := by decide

example : aperyCubeProduct 0 = 1 := by decide
example : aperyCubeProduct 1 = 27 := by decide
example : aperyCubeProduct 2 = 20577 := by decide
example : aperyCubeProduct 3 = 60353937 := by decide

example : ¬ Nat.ModEq (2 ^ 5) (aperyCubeProduct 2) 27 := by decide
example : Nat.ModEq (3 ^ 5) (aperyCubeProduct 3) 27 := by decide
example (h : apery_cube_product_prime_congruence) :
    Nat.ModEq (3 ^ 5) (aperyCubeProduct 3) 27 := by
  have claim : ∀ p : ℕ, p.Prime → 3 ≤ p →
      Nat.ModEq (p ^ 5) (aperyCubeProduct p) 27 := h
  exact claim 3 (by decide) (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : apery_cube_product_prime_congruence) :
    (∀ p : ℕ, p.Prime → 3 ≤ p → Nat.ModEq (p ^ 5) (aperyCubeProduct p) 27) := by
  exact h

example (h :
    (∀ p : ℕ, p.Prime → 3 ≤ p → Nat.ModEq (p ^ 5) (aperyCubeProduct p) 27)) :
      apery_cube_product_prime_congruence := by
  exact h
