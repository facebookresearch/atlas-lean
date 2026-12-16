/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.SignedMaskCorrelationMatrixComposition

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum

/-!
# Tests for composition of signed mask-correlation matrices

These tests apply `Cslib.Crypto.SymmetricKey.MaskCorrelation.signedMaskCorrelationMatrix_comp`
to a nonbijective map from three bits to two bits, followed by a one-bit AND or NAND.
The private map `CSLibExtTest.ComputerScience.SignedMaskCorrelationMatrixComposition.duplicate`
duplicates the first input bit; the private map
`CSLibExtTest.ComputerScience.SignedMaskCorrelationMatrixComposition.nand` negates the AND
of its two inputs. Tests check positive and negative correlations, two nonzero intermediate
contributions, cancellation involving the zero intermediate mask, and zero endpoint masks.
A matrix equality corollary checks the input-mask-first multiplication order.

## Main results

The examples specialize
`Cslib.Crypto.SymmetricKey.MaskCorrelation.signedMaskCorrelationMatrix_comp` and derive
its matrix form.
-/

@[expose] public section

open scoped BigOperators

namespace CSLibExtTest.ComputerScience.SignedMaskCorrelationMatrixComposition

open Cslib.Crypto.SymmetricKey.PilingUp Cslib.Crypto.SymmetricKey.MaskCorrelation

private def duplicate (x : Fin 3 → Bool) : Fin 2 → Bool := fun _ => x 0

private def nand (y : Fin 2 → Bool) : Fin 1 → Bool := fun _ => !(y 0 && y 1)

example :
    (∑ v : Fin 2 → Bool,
      correlationMatrix duplicate (fun i => decide (i = 0)) v *
        correlationMatrix nand v (fun _ => true)) = -1 := by
  rw [← signedMaskCorrelationMatrix_comp 3 2 1 (by decide) (by decide) (by decide)
    duplicate nand (fun i => decide (i = 0)) (fun _ => true)]
  simp only [correlationMatrix, walshMatrix, Matrix.of_apply, Function.comp_apply,
    StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
    duplicate, nand, parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  norm_num

example :
    correlationMatrix duplicate (fun i => decide (i = 0)) (fun i => decide (i = 0)) *
        correlationMatrix nand (fun i => decide (i = 0)) (fun _ => true) = -1 / 2 ∧
      correlationMatrix duplicate (fun i => decide (i = 0)) (fun i => decide (i = 1)) *
        correlationMatrix nand (fun i => decide (i = 1)) (fun _ => true) = -1 / 2 := by
  simp only [correlationMatrix, walshMatrix, Matrix.of_apply,
    StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
    duplicate, nand, parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  norm_num

example :
    (∑ v : Fin 2 → Bool,
      correlationMatrix duplicate (fun i => decide (i = 0)) v *
        correlationMatrix (fun y : Fin 2 → Bool => fun _ : Fin 1 => y 0 && y 1)
          v (fun _ => true)) = 1 := by
  rw [← signedMaskCorrelationMatrix_comp 3 2 1 (by decide) (by decide) (by decide)
    duplicate (fun y : Fin 2 → Bool => fun _ : Fin 1 => y 0 && y 1)
    (fun i => decide (i = 0)) (fun _ => true)]
  simp only [correlationMatrix, walshMatrix, Matrix.of_apply, Function.comp_apply,
    StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
    duplicate, parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  norm_num

example :
    (∑ v : Fin 2 → Bool,
      correlationMatrix duplicate (fun _ => false) v *
        correlationMatrix nand v (fun _ => true)) = 0 := by
  rw [← signedMaskCorrelationMatrix_comp 3 2 1 (by decide) (by decide) (by decide)
    duplicate nand (fun _ => false) (fun _ => true)]
  simp only [correlationMatrix, walshMatrix, Matrix.of_apply, Function.comp_apply,
    StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
    duplicate, nand, parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  norm_num

example :
    correlationMatrix duplicate (fun _ => false) (fun _ => false) *
        correlationMatrix nand (fun _ => false) (fun _ => true) = -1 / 2 ∧
      correlationMatrix duplicate (fun _ => false) (fun _ => true) *
        correlationMatrix nand (fun _ => true) (fun _ => true) = 1 / 2 := by
  simp only [correlationMatrix, walshMatrix, Matrix.of_apply,
    StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
    duplicate, nand, parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h : (2 : ZMod 2) ≠ 1 := by decide
  norm_num [h]

example :
    (∑ v : Fin 2 → Bool,
      correlationMatrix duplicate (fun i => decide (i = 0)) v *
        correlationMatrix nand v (fun _ => false)) = 0 := by
  rw [← signedMaskCorrelationMatrix_comp 3 2 1 (by decide) (by decide) (by decide)
    duplicate nand (fun i => decide (i = 0)) (fun _ => false)]
  simp only [correlationMatrix, walshMatrix, Matrix.of_apply, Function.comp_apply,
    StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
    duplicate, nand, parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  norm_num

example :
    (∑ v : Fin 2 → Bool,
      correlationMatrix duplicate (fun _ => false) v *
        correlationMatrix nand v (fun _ => false)) = 1 := by
  rw [← signedMaskCorrelationMatrix_comp 3 2 1 (by decide) (by decide) (by decide)
    duplicate nand (fun _ => false) (fun _ => false)]
  simp only [correlationMatrix, walshMatrix, Matrix.of_apply, Function.comp_apply,
    StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
    duplicate, nand, parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  norm_num

example (n m ℓ : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (S : (Fin n → Bool) → (Fin m → Bool))
    (T : (Fin m → Bool) → (Fin ℓ → Bool)) :
    correlationMatrix (T ∘ S) = correlationMatrix S * correlationMatrix T := by
  classical
  ext u w
  exact signedMaskCorrelationMatrix_comp n m ℓ hn hm hℓ S T u w

end CSLibExtTest.ComputerScience.SignedMaskCorrelationMatrixComposition

end
