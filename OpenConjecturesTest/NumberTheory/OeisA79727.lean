/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA79727.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA79727

open OpenConjectures.NumberTheory.OeisA3625

example : centralBinomialCubeSum 0 = 1 := by decide
example : centralBinomialCubeSum 1 = 9 := by decide
example : centralBinomialCubeSum 2 = 225 := by decide
example : centralBinomialCubeSum 3 = 8225 := by decide
example : Nat.ModEq (3 ^ 3) (centralBinomialCubeSum 9) 17 := by decide
example : Nat.ModEq (3 ^ 3) (centralBinomialCubeSum 6) 9 := by decide
example : Nat.ModEq (3 ^ 4) (centralBinomialCubeSum 4) 9 := by decide
example : (15 ^ 2 : ℕ) ∣ centralBinomialCubeSum 7 := by decide
-- The excluded empty-product case is an established unit-divisibility fact.
example : (1 : ℕ) ^ 2 ∣ centralBinomialCubeSum 0 := by decide
example (h : central_binomial_cube_prime_square_congruence) :
    Nat.ModEq (3 ^ 3) (centralBinomialCubeSum 9) 17 := by
  have claim : ∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
      Nat.ModEq (p ^ 3) (centralBinomialCubeSum (p ^ 2)) (8 + p ^ 2) := h
  exact claim 3 (by unfold IsPrimeThreeFiveSixModSeven; decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : central_binomial_cube_prime_square_congruence) :
    (∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 3) (centralBinomialCubeSum (p ^ 2)) (8 + p ^ 2)) := by
  exact h

example (h :
    (∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 3) (centralBinomialCubeSum (p ^ 2)) (8 + p ^ 2))) :
      central_binomial_cube_prime_square_congruence := by
  exact h

example (h : central_binomial_cube_prime_predecessor_congruence) :
    (∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 3) (centralBinomialCubeSum (p * (p - 1))) (p ^ 2)) := by
  exact h

example (h :
    (∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 3) (centralBinomialCubeSum (p * (p - 1))) (p ^ 2))) :
      central_binomial_cube_prime_predecessor_congruence := by
  exact h

example (h : central_binomial_cube_half_square_congruence) :
    (∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 4) (centralBinomialCubeSum ((p ^ 2 - 1) / 2)) (p ^ 2)) := by
  exact h

example (h :
    (∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 4) (centralBinomialCubeSum ((p ^ 2 - 1) / 2)) (p ^ 2))) :
      central_binomial_cube_half_square_congruence := by
  exact h

example (h : central_binomial_cube_squarefree_product_divisibility) :
    (∀ S : Finset ℕ, S.Nonempty → (∀ p ∈ S, IsPrimeThreeFiveSixModSeven p) →
    let n := ∏ p ∈ S, p
    n ^ 2 ∣ centralBinomialCubeSum ((n - 1) / 2)) := by
  exact h

example (h :
    (∀ S : Finset ℕ, S.Nonempty → (∀ p ∈ S, IsPrimeThreeFiveSixModSeven p) →
    let n := ∏ p ∈ S, p
    n ^ 2 ∣ centralBinomialCubeSum ((n - 1) / 2))) :
      central_binomial_cube_squarefree_product_divisibility := by
  exact h
