/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA364173.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA364173

example : nineTwoThreeHalvesFactorialRatio 0 = 1 := by norm_num [nineTwoThreeHalvesFactorialRatio,
  Nat.factorial, Finset.prod_range_succ]
example : nineTwoThreeHalvesFactorialRatio 1 = 128 := by norm_num
  [nineTwoThreeHalvesFactorialRatio, Nat.factorial, Finset.prod_range_succ]
example : nineTwoThreeHalvesFactorialRatio 2 = 43758 := by norm_num
  [nineTwoThreeHalvesFactorialRatio, Nat.factorial, Finset.prod_range_succ]
example : (nineTwoThreeHalvesFactorialRatio 1).den = 1 := by
  have h : nineTwoThreeHalvesFactorialRatio 1 = 128 := by
    norm_num [nineTwoThreeHalvesFactorialRatio, Nat.factorial, Finset.prod_range_succ]
  rw [h]
  rfl
example (h : nine_two_three_halves_integral_supercongruence) (n : ℕ) (hn : 1 ≤ n) :
    (nineTwoThreeHalvesFactorialRatio n).den = 1 := by
  have source_claim : ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
      let x := nineTwoThreeHalvesFactorialRatio (n * p ^ r)
      let y := nineTwoThreeHalvesFactorialRatio (n * p ^ (r - 1))
      x.den = 1 ∧ y.den = 1 ∧ Int.ModEq (p ^ (3 * r)) x.num y.num := h
  simpa only [Nat.sub_self, pow_zero, Nat.mul_one] using
    (source_claim 5 n 1 (by decide) (by decide) hn (by decide)).2.1

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : nine_two_three_halves_integral_supercongruence) :
    (∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    let x := nineTwoThreeHalvesFactorialRatio (n * p ^ r)
    let y := nineTwoThreeHalvesFactorialRatio (n * p ^ (r - 1))
    x.den = 1 ∧ y.den = 1 ∧ Int.ModEq (p ^ (3 * r)) x.num y.num) := by
  exact h

example (h :
    (∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    let x := nineTwoThreeHalvesFactorialRatio (n * p ^ r)
    let y := nineTwoThreeHalvesFactorialRatio (n * p ^ (r - 1))
    x.den = 1 ∧ y.den = 1 ∧ Int.ModEq (p ^ (3 * r)) x.num y.num)) :
      nine_two_three_halves_integral_supercongruence := by
  exact h
