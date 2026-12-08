/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA364178.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA364178

example : tenThreeHalfFactorialRatio 0 = 1 := by norm_num [tenThreeHalfFactorialRatio,
  Nat.factorial, Finset.prod_range_succ]
example : tenThreeHalfFactorialRatio 1 = 168 := by norm_num [tenThreeHalfFactorialRatio,
  Nat.factorial, Finset.prod_range_succ]
example : tenThreeHalfFactorialRatio 2 = 83980 := by norm_num [tenThreeHalfFactorialRatio,
  Nat.factorial, Finset.prod_range_succ]
example : (tenThreeHalfFactorialRatio 1).den = 1 := by
  have h : tenThreeHalfFactorialRatio 1 = 168 := by
    norm_num [tenThreeHalfFactorialRatio, Nat.factorial, Finset.prod_range_succ]
  rw [h]
  rfl
example (h : ten_three_half_integral_supercongruence) (n : ℕ) (hn : 1 ≤ n) :
    (tenThreeHalfFactorialRatio n).den = 1 := by
  have source_claim : ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
      let x := tenThreeHalfFactorialRatio (n * p ^ r)
      let y := tenThreeHalfFactorialRatio (n * p ^ (r - 1))
      x.den = 1 ∧ y.den = 1 ∧ Int.ModEq (p ^ (3 * r)) x.num y.num := h
  simpa only [Nat.sub_self, pow_zero, Nat.mul_one] using
    (source_claim 5 n 1 (by decide) (by decide) hn (by decide)).2.1

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : ten_three_half_integral_supercongruence) :
    (∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    let x := tenThreeHalfFactorialRatio (n * p ^ r)
    let y := tenThreeHalfFactorialRatio (n * p ^ (r - 1))
    x.den = 1 ∧ y.den = 1 ∧ Int.ModEq (p ^ (3 * r)) x.num y.num) := by
  exact h

example (h :
    (∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    let x := tenThreeHalfFactorialRatio (n * p ^ r)
    let y := tenThreeHalfFactorialRatio (n * p ^ (r - 1))
    x.den = 1 ∧ y.den = 1 ∧ Int.ModEq (p ^ (3 * r)) x.num y.num)) :
      ten_three_half_integral_supercongruence := by
  exact h
