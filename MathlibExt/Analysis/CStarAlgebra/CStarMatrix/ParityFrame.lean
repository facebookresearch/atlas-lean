/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.ParityCompression
import Mathlib.Tactic.SplitIfs

/-!
# Finite algebraic parity-frame equations

The actual insertion and sampling maps satisfy their composition and row
partition identities, including size zero. The right-hand side is literal
zero padding, so only additive complex-module coefficients are needed.
No norm, unit, commutative multiplication, raw-limit or completed frame is used.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CStarMatrix

universe u

/-- Let `A` be a complex module. For natural numbers `N`, `ε : Fin 2`,
`X : CStarMatrix (Fin N) (Fin N) A` and `i` and `j : Fin (2 * N)`. Assume `i.val % 2 ≠ ε.val`.
Entries of the inserted square in rows whose parity differs from `ε` are zero.
-/
private theorem parityRowInsertLinear_apply_of_parity_ne
    {A : Type u} [AddCommMonoid A] [Module ℂ A]
    (N : ℕ) (ε : Fin 2) (X : CStarMatrix (Fin N) (Fin N) A)
    (i j : Fin (2 * N)) (hp : i.val % 2 ≠ ε.val) :
    parityRowInsertLinear N ε X i j = 0 := by
  rw [parityRowInsertLinear_apply]
  exact dite_eq_right (fun h => hp h.2.2)

/-- Let `A` be a complex module. For natural numbers `N`, `ε` and `δ : Fin 2` and `X : CStarMatrix (Fin
N) (Fin N) A`. Sampling inserted parity rows recovers the padded for matching parities and is zero
for distinct parities.
-/
theorem parityRowCompressLinear_insert
    {A : Type u} [AddCommMonoid A] [Module ℂ A]
    (N : ℕ) (ε δ : Fin 2) (X : CStarMatrix (Fin N) (Fin N) A) :
    parityRowCompressLinear (2 * N) ε (parityRowInsertLinear N δ X) =
      if ε = δ then
        ofMatrix (Matrix.zeroExtend (by omega : N ≤ 2 * N) (ofMatrix.symm X))
      else 0 := by
  apply CStarMatrix.ext
  intro i j
  rw [parityRowCompressLinear_apply]
  by_cases heq : ε = δ
  · rw [ite_eq_left heq]
    subst δ
    simp only [ofMatrix_apply, Matrix.zeroExtend_apply]
    by_cases hi : i.val < N
    · rw [dite_eq_left (by omega : 2 * i.val + ε.val < 2 * N), dite_eq_left hi]
      by_cases hj : j.val < N
      · rw [dite_eq_left hj]
        exact parityRowInsertLinear_apply_row N ε X ⟨i.val, hi⟩ j hj
      · rw [dite_eq_right hj]
        exact parityRowInsertLinear_apply_of_col N ε X (parityRowEmbedding N ε ⟨i.val, hi⟩) j
          (Nat.le_of_not_gt hj)
    · rw [dite_eq_right (by omega : ¬ 2 * i.val + ε.val < 2 * N), dite_eq_right hi]
  · rw [ite_eq_right heq, zero_apply]
    have hne : ε.val ≠ δ.val := fun h => heq (Fin.ext h)
    split_ifs with hout
    · apply parityRowInsertLinear_apply_of_parity_ne N δ X ⟨2 * i.val + ε.val, hout⟩ j
      change (2 * i.val + ε.val) % 2 ≠ δ.val
      omega
    · rfl

/-- Let `A` be a complex module. For natural numbers `N`, `ε : Fin 2`,
`X : CStarMatrix (Fin N) (Fin N) A` and `i` and `j : Fin (2 * N)`. Assume `i.val % 2 = ε.val`.
On rows of parity `ε`, reinserting the sampled parity-`ε` rows gives the padded source entry.
-/
private theorem parityRowInsertLinear_compress_apply_of_parity
    {A : Type u} [AddCommMonoid A] [Module ℂ A]
    (N : ℕ) (ε : Fin 2) (X : CStarMatrix (Fin N) (Fin N) A)
    (i j : Fin (2 * N)) (hp : i.val % 2 = ε.val) :
    parityRowInsertLinear N ε (parityRowCompressLinear N ε X) i j =
      ofMatrix (Matrix.zeroExtend (by omega : N ≤ 2 * N) (ofMatrix.symm X)) i j := by
  have hrow : 2 * (i.val / 2) + ε.val = i.val := by omega
  have hhalf : i.val / 2 < N := by
    have hibound := i.is_lt
    omega
  simp only [parityRowInsertLinear_apply, parityRowCompressLinear_apply, hrow, hhalf, hp,
    true_and, and_true, ofMatrix_apply, Matrix.zeroExtend_apply]
  split_ifs <;> rfl

/-- Let `A` be a complex module. For natural numbers `N` and `X : CStarMatrix (Fin N) (Fin N) A`.
Reinsert the two sampled parities to obtain the exact padded source matrix.
-/
theorem parityRowInsertLinear_compress_partition
    {A : Type u} [AddCommMonoid A] [Module ℂ A]
    (N : ℕ) (X : CStarMatrix (Fin N) (Fin N) A) :
    parityRowInsertLinear N (0 : Fin 2) (parityRowCompressLinear N (0 : Fin 2) X) +
        parityRowInsertLinear N (1 : Fin 2) (parityRowCompressLinear N (1 : Fin 2) X) =
      ofMatrix (Matrix.zeroExtend (by omega : N ≤ 2 * N) (ofMatrix.symm X)) := by
  apply CStarMatrix.ext
  intro i j
  rw [add_apply]
  rcases Nat.mod_two_eq_zero_or_one i.val with hp | hp
  · rw [parityRowInsertLinear_compress_apply_of_parity N 0 X i j hp,
      parityRowInsertLinear_apply_of_parity_ne N 1 (parityRowCompressLinear N 1 X) i j
        (by rw [hp]; decide), add_zero]
  · rw [parityRowInsertLinear_apply_of_parity_ne N 0 (parityRowCompressLinear N 0 X) i j
        (by rw [hp]; decide),
      parityRowInsertLinear_compress_apply_of_parity N 1 X i j hp, zero_add]

end CStarMatrix
