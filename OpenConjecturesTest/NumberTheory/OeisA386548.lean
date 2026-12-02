/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA386548.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA386548

example : diagonalQuadraticRationalCoefficient 0 = 1 := by decide
example : diagonalQuadraticRationalCoefficient 1 = 0 := by decide
example : diagonalQuadraticRationalCoefficient 2 = -2 := by decide
example : diagonalQuadraticRationalCoefficient 3 = -3 := by decide

example (h : diagonal_quadratic_rational_supercongruence) :
    Int.ModEq (5 ^ 2) (diagonalQuadraticRationalCoefficient 10)
      (diagonalQuadraticRationalCoefficient 2) := by
  have claim : ∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
      Int.ModEq (p ^ (2 * k)) (diagonalQuadraticRationalCoefficient (n * p ^ k))
        (diagonalQuadraticRationalCoefficient (n * p ^ (k - 1))) := h
  exact claim 5 2 1 (by decide) (by decide) (by decide) (by decide)

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : diagonal_quadratic_rational_supercongruence) :
    (∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
    Int.ModEq (p ^ (2 * k)) (diagonalQuadraticRationalCoefficient (n * p ^ k))
      (diagonalQuadraticRationalCoefficient (n * p ^ (k - 1)))) := by
  exact h

example (h :
    (∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
    Int.ModEq (p ^ (2 * k)) (diagonalQuadraticRationalCoefficient (n * p ^ k))
      (diagonalQuadraticRationalCoefficient (n * p ^ (k - 1))))) :
        diagonal_quadratic_rational_supercongruence := by
  exact h
