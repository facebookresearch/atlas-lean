/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrinomialAlternatingWeightedDiagonal
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MetaMathlibExt
open scoped BigOperators

private noncomputable def weightedSum (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (2 * n / 3 + 1),
    (trinomialCoefficient (n - k) k : ℚ) * n / (n - k : ℕ) * (-1) ^ k

-- Check the first positive index as well as each residue in a later full cycle.
example : weightedSum 1 = 1 := (sum_trinomialCoefficient_diagonal_alternating 1 (by decide)).1
  (.inl (by decide))

example : weightedSum 5 = 1 := (sum_trinomialCoefficient_diagonal_alternating 5 (by decide)).1
  (.inl (by decide))

example : weightedSum 6 = -1 := (sum_trinomialCoefficient_diagonal_alternating 6 (by decide)).2.1
  (by decide)

example : weightedSum 7 = 1 := (sum_trinomialCoefficient_diagonal_alternating 7 (by decide)).1
  (.inr (by decide))

example : weightedSum 8 = 3 := (sum_trinomialCoefficient_diagonal_alternating 8 (by decide)).2.2
  (by decide)

-- Independently evaluate the sum at the boundary (only the unit term).
example : weightedSum 1 = 1 := by
  norm_num [weightedSum, Finset.sum_range_succ, trinomialCoefficient,
    Polynomial.coeff_X_pow]

-- A direct check distinguishes the two even residues: n = 2 has terms 1 and -2.
example : weightedSum 2 = -1 := by
  have h₀ : trinomialCoefficient 2 0 = 1 := by
    simp [trinomialCoefficient, Polynomial.coeff_zero_eq_eval_zero]
  norm_num [weightedSum, Finset.sum_range_succ, h₀, trinomialCoefficient_one_one]

-- Independently compute the weighted terms at n = 3. In particular k = 1 contributes
-- -3 and k = 2 is the last index (attains the floor) and contributes +3.
example : weightedSum 3 = 1 - 3 + 3 := by
  have h₀ : trinomialCoefficient 3 0 = 1 := by
    simp [trinomialCoefficient, Polynomial.coeff_zero_eq_eval_zero]
  have h₁ : trinomialCoefficient 2 1 = 2 := by
    unfold trinomialCoefficient
    ring_nf
    norm_num [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    change (1 : Polynomial ℕ).coeff 1 = 0
    rw [Polynomial.coeff_one]
    decide
  have h₂ : trinomialCoefficient 1 2 = 1 := by
    norm_num [trinomialCoefficient, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
  norm_num [weightedSum, Finset.sum_range_succ, h₀, h₁, h₂]

private def lambdaSequence : ℕ → ℤ
  | 0 => 3
  | 1 => 2
  | 2 => 0
  | n + 3 => 2 * lambdaSequence (n + 2) - 2 * lambdaSequence (n + 1) + 2 * lambdaSequence n

private theorem lambdaSequence_rec (n : ℕ) :
    lambdaSequence (n + 3) =
      2 * lambdaSequence (n + 2) - 2 * lambdaSequence (n + 1) + 2 * lambdaSequence n := by
  rw [lambdaSequence]

private noncomputable def unsignedWeightedSum (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (2 * n / 3 + 1),
    (trinomialCoefficient (n - k) k : ℚ) * n / (n - k : ℕ)

-- At the first positive index only the term at k = 0 survives.
example : unsignedWeightedSum 1 = 1 := by
  have h : (2 : ℚ) ^ 1 * unsignedWeightedSum 1 = (lambdaSequence 3 : ℚ) :=
    two_pow_mul_sum_trinomialCoefficient_diagonal_weighted lambdaSequence rfl rfl rfl
      lambdaSequence_rec 1 (by decide)
  norm_num [lambdaSequence] at h
  exact h

-- At n = 2 the k = 1 term has weight 2. The resulting sum is 3, and scaling gives 12.
example : (lambdaSequence 6 : ℚ) = 12 := by
  have h : (2 : ℚ) ^ 2 * unsignedWeightedSum 2 = (lambdaSequence 6 : ℚ) :=
    two_pow_mul_sum_trinomialCoefficient_diagonal_weighted lambdaSequence rfl rfl rfl
      lambdaSequence_rec 2 (by decide)
  have h₀ : trinomialCoefficient 2 0 = 1 := by
    simp [trinomialCoefficient, Polynomial.coeff_zero_eq_eval_zero]
  norm_num [unsignedWeightedSum, Finset.sum_range_succ, h₀, trinomialCoefficient_one_one] at h
  exact h.symm

open PowerSeries

private noncomputable def diagonalKernel (n : ℕ) (f : PowerSeries ℚ) : ℚ :=
  coeff (2 * n) ((1 - X + X ^ 2) ^ (n - 1) * (3 - 4 * X + 2 * X ^ 2) * (1 - X)⁻¹ *
    f.subst (X ^ 3 * ((1 - X + X ^ 2) * (1 - X))⁻¹))

-- Probe the constant, linear and quadratic inputs; the last is exactly at the cutoff for n = 3.
example : diagonalKernel 1 1 = 1 := by
  rw [diagonalKernel, ← sum_trinomialCoefficient_diagonal_weighted 1 (by decide)]
  norm_num [Finset.sum_range_succ, trinomialCoefficient, Polynomial.coeff_zero_eq_eval_zero]

example : diagonalKernel 2 X = 2 := by
  rw [diagonalKernel, ← sum_trinomialCoefficient_diagonal_weighted 2 (by decide)]
  norm_num [Finset.sum_range_succ, coeff_X, trinomialCoefficient_one_one]

example : diagonalKernel 3 (X ^ 2) = 3 := by
  rw [diagonalKernel, ← sum_trinomialCoefficient_diagonal_weighted 3 (by decide)]
  norm_num [Finset.sum_range_succ, coeff_X_pow, trinomialCoefficient, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]

-- The same monomial is already beyond the cutoff at n = 2.
example : diagonalKernel 2 (X ^ 2) = 0 := by
  rw [diagonalKernel, ← sum_trinomialCoefficient_diagonal_weighted 2 (by decide)]
  norm_num [Finset.sum_range_succ, coeff_X_pow]
