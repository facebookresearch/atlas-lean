/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA363414.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA363414

example : gaussianProductHalfImaginary 0 = 0 := by decide
example : gaussianProductHalfImaginary 1 = 1 := by decide
example : gaussianProductHalfImaginary 2 = 3 := by decide
example : gaussianProductHalfImaginary 3 = -18 := by decide
example : gaussianProductHalfImaginary 4 = -190 := by decide
example (h : split_prime_gaussian_valuation_asymptotic) :
    ∀ᶠ n in Filter.atTop, gaussianProductHalfImaginary n ≠ 0 := by
  have source_claim : ∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∀ᶠ n in Filter.atTop, gaussianProductHalfImaginary n ≠ 0) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (padicValInt p (gaussianProductHalfImaginary n) : ℝ))
        (fun n : ℕ => (n : ℝ) / ((p : ℝ) - 1)) := h
  exact (source_claim 5 (by decide) (by decide)).1

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : split_prime_gaussian_valuation_asymptotic) :
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
    (∀ᶠ n in Filter.atTop, gaussianProductHalfImaginary n ≠ 0) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (padicValInt p (gaussianProductHalfImaginary n) : ℝ))
      (fun n : ℕ => (n : ℝ) / ((p : ℝ) - 1))) := by
  exact h

example (h :
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
    (∀ᶠ n in Filter.atTop, gaussianProductHalfImaginary n ≠ 0) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (padicValInt p (gaussianProductHalfImaginary n) : ℝ))
      (fun n : ℕ => (n : ℝ) / ((p : ℝ) - 1)))) : split_prime_gaussian_valuation_asymptotic := by
  exact h

-- The added nonzero conclusion follows from the source asymptotic; it is no extra hypothesis.
example (p : ℕ) (hp : 2 ≤ p) (a : ℕ → ℤ)
    (h : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (padicValInt p (a n) : ℝ))
      (fun n : ℕ => (n : ℝ) / ((p : ℝ) - 1))) :
    ∀ᶠ n in Filter.atTop, a n ≠ 0 := by
  have hden : 0 < (p : ℝ) - 1 := by exact_mod_cast (by omega : 0 < (p : ℤ) - 1)
  have hpositive := h.eventually_pos (show ∀ᶠ n : ℕ in Filter.atTop,
      0 < (n : ℝ) / ((p : ℝ) - 1) from by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_pos (by exact_mod_cast (by omega : 0 < n)) hden)
  filter_upwards [hpositive] with n hn
  intro hz
  simp [hz] at hn
