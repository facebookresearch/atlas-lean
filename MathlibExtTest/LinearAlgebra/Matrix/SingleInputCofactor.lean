/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SingleInputCofactor
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Perm

/-! # Tests of the input-row/output-column convention -/

open Matrix

-- A nonsymmetric matrix and odd row-plus-column parity: transposing would give -3, not -5.
example (v : Fin 2 → ℤ) (h : (!![2, 3; 5, 7] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
    Pi.single 0 (-1)) : v 1 = -5 := by
  have hc := Matrix.det_mul_apply_of_mulVec_eq_single (1 : Fin 2) h
  have hm : ((!![2, 3; 5, 7] : Matrix (Fin 2) (Fin 2) ℤ).submatrix
      (0 : Fin 2).succAbove (1 : Fin 2).succAbove).det = 5 := by rw [Matrix.det_fin_one]; rfl
  have hd : (!![2, 3; 5, 7] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
    rw [Matrix.det_fin_two]; decide
  rw [hm, hd] at hc
  change (-1 : ℤ) * v 1 = 5 at hc
  simpa only [neg_one_mul, neg_neg] using congrArg Neg.neg hc

-- Closing an off-diagonal path adds the edge from the omitted column to the omitted row.
example : Matrix.completeMinorPerm (0 : Fin 3) 2 1 2 = 0 ∧
    Matrix.completeMinorPerm (0 : Fin 3) 2 1 0 = 1 := by decide

-- The number of potentially nonzero permutation products is bounded by the minor size factorial.
example {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (i o : Fin (n + 1)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      (∏ k, A (i.succAbove (σ k)) (o.succAbove k)) ≠ 0).card ≤ n.factorial := by
  simpa only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using
    Finset.card_filter_le Finset.univ (fun σ : Equiv.Perm (Fin n) =>
      (∏ k, A (i.succAbove (σ k)) (o.succAbove k)) ≠ 0)

-- For one node the input and output coincide; the empty minor has determinant one.
example (A : Matrix (Fin 1) (Fin 1) ℤ) :
    (A.submatrix (0 : Fin 1).succAbove (0 : Fin 1).succAbove).det = 1 := Matrix.det_isEmpty
