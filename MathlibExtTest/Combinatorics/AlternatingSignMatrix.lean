/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AlternatingSignMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum

/-! # Tests for the alternating sign matrix theorem -/

open MathlibExt.Combinatorics.AlternatingSignMatrixWanted.Combinatorics.AlternatingSignMatrix
open MathlibExt.Combinatorics.AlternatingSignMatrix

-- The `3 × 3` alternating sign matrix with an entry `-1`.
example : IsAlternatingSignMatrix !![(0 : ℤ), 1, 0; 1, -1, 1; 0, 1, 0] := by
  simp [IsAlternatingSignMatrix, IsZeroOrOne, rowPartialSum, colPartialSum, Fin.forall_fin_succ,
    Finset.sum_filter, Fin.sum_univ_succ]

-- Entries in `{-1, 0, 1}` and all row and column sums `1` do not suffice: here the partial sum
-- of the second row up to its first entry is `-1`.
example : ¬ IsAlternatingSignMatrix !![(1 : ℤ), -1, 1; -1, 1, 1; 1, 1, -1] := by
  intro h
  have h10 := h.2.1 1 0
  simp [IsZeroOrOne, rowPartialSum, Finset.sum_filter] at h10

-- The exponents `0, 1, 3, 4, 6, 7`.
example : (List.range 6).map robbinsExponent = [0, 1, 3, 4, 6, 7] := by
  decide

-- The partition function of size `1` is the weight of the single entry `1`.
example {R : Type*} [CommRing R] (q qinv : R) (x y : Fin 1 → R) :
    partitionFn q qinv x y = (q ^ 2 - qinv ^ 2) * x 0 := by
  have hA : IsAlternatingSignMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    simp [IsAlternatingSignMatrix, IsZeroOrOne, rowPartialSum, colPartialSum, Fin.forall_fin_one]
  have h1 : ∀ A : ASMatrix 1, A.1 0 0 = 1 := fun A => by
    simpa using A.2.2.2.2.1 0
  rw [partitionFn, Fintype.sum_eq_single ⟨1, hA⟩ fun A hne => absurd (Subtype.ext (by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h1 A]
    simp)) hne]
  simp [vertexWeight]

-- The alternant identity for `n = 1` holds with the sign `-1`: both determinants are `b - a`
-- and `a - b`.
example (a b : ℚ) :
    (Matrix.fromBlocks (Matrix.of fun (i m : Fin 1) => ![a] i ^ (3 * (m : ℕ)))
        (Matrix.of fun (i m : Fin 1) => ![a] i ^ (3 * (m : ℕ) + 1))
        (Matrix.of fun (j m : Fin 1) => ![b] j ^ (3 * (m : ℕ)))
        (Matrix.of fun (j m : Fin 1) => ![b] j ^ (3 * (m : ℕ) + 1))).det = b - a ∧
      (Matrix.of fun i j : Fin 1 =>
        (![a] i - ![b] j) * ∏ k ∈ Finset.univ.erase j, (![a] i ^ 3 - ![b] k ^ 3)).det = a - b := by
  have h1 : (Matrix.of fun (i m : Fin 1) => ![a] i ^ (3 * (m : ℕ))) = 1 := by
    ext i m
    rw [Subsingleton.elim i 0, Subsingleton.elim m 0]
    simp
  refine ⟨?_, ?_⟩
  · rw [h1, Matrix.det_fromBlocks_one₁₁, Matrix.det_unique]
    simp [Matrix.mul_apply]
  · rw [Matrix.det_unique]
    simp

-- The Robbins numbers 1, 1, 2, 7, 42.
example : robbinsProduct 0 = 1 := by
  norm_num [robbinsProduct]

example : robbinsProduct 1 = 1 := by
  norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]

example : robbinsProduct 2 = 2 := by
  norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]

example : robbinsProduct 3 = 7 := by
  norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]

example : robbinsProduct 4 = 42 := by
  norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]

-- There are seven `3 × 3` alternating sign matrices.
example : Nat.card (ASMatrix 3) = 7 := by
  have h := alternating_sign_matrix_count 3
  have h3 : robbinsProduct 3 = 7 := by
    norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]
  exact_mod_cast h.trans h3

-- There are forty-two `4 × 4` alternating sign matrices.
example : Nat.card (ASMatrix 4) = 42 := by
  have h := alternating_sign_matrix_count 4
  have h4 : robbinsProduct 4 = 42 := by
    norm_num [robbinsProduct, Finset.prod_range_succ, Nat.factorial]
  exact_mod_cast h.trans h4
