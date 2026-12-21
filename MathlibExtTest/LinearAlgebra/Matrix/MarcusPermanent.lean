/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MarcusPermanent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset Equiv Matrix
open scoped Matrix ComplexOrder

-- Every nonnegative diagonal realizes both equalities, including diagonals with a zero.
example {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℂ) (i : I) :
    let A := diagonal d
    let B : Matrix {j // j ≠ i} {j // j ≠ i} ℂ := A.submatrix Subtype.val Subtype.val
    (∏ j, A j j) = A i i * B.permanent ∧ A i i * B.permanent = A.permanent := by
  intro A B; simp only [B, A, submatrix_diagonal d Subtype.val Subtype.val_injective,
    permanent_diagonal, diagonal_apply_eq, Function.comp_apply]
  exact ⟨Fintype.prod_eq_mul_prod_subtype_ne d i, (Fintype.prod_eq_mul_prod_subtype_ne d i).symm⟩

-- A singular Gram matrix with genuinely imaginary entries. The two three-cycle terms
-- are negative, so bounding each summand of the permanent by zero would be invalid.
example :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      !![1, 1, -Complex.I; 1, 2, Complex.I; Complex.I, -Complex.I, 5]
    let B : Matrix {j : Fin 3 // j ≠ 0} {j : Fin 3 // j ≠ 0} ℂ :=
      A.submatrix Subtype.val Subtype.val
    A.PosSemidef ∧ (∏ j, A j j) = 10 ∧ A 0 0 * B.permanent = 11 ∧ A.permanent = 16 ∧
      (∏ j, A j j) ≤ A 0 0 * B.permanent ∧ A 0 0 * B.permanent ≤ A.permanent := by
  intro A B
  let Z : Matrix (Fin 2) (Fin 3) ℂ := !![1, 1, -Complex.I; 0, 1, 2 * Complex.I]
  have rep : A = Zᴴ * Z := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Z, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Complex.I_mul_I,
        map_ofNat] <;> ring_nf
    norm_num [Complex.I_sq]
  have psd : A.PosSemidef := rep ▸ posSemidef_conjTranspose_mul_self Z
  refine ⟨psd, by norm_num [A, Fin.prod_univ_succ], ?_, ?_, psd.permanent_delete_bounds 0⟩
  · let u : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
    let v : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
    have perm : (univ : Finset (Perm {j : Fin 3 // j ≠ 0})) = {1, swap u v} := by decide +revert
    have el : (univ : Finset {j : Fin 3 // j ≠ 0}) = {u, v} := by decide +revert
    have ne : (1 : Perm {j : Fin 3 // j ≠ 0}) ≠ swap u v := by decide +revert
    rw [permanent, perm, sum_insert (by simpa using ne), sum_singleton, el]
    norm_num [A, B, submatrix_apply, u, v, Equiv.swap_apply_def, Complex.I_mul_I]
  · let s := swap (0 : Fin 3) 1
    let t := swap (1 : Fin 3) 2
    let r := swap (0 : Fin 3) 2
    have enum : (univ : Finset (Perm (Fin 3))) = {1, s, t, r, s * t, t * s} := by decide +revert
    rw [permanent, enum]
    repeat rw [sum_insert (by decide +revert)]
    rw [sum_singleton]
    norm_num [s, t, r, A, Fin.prod_univ_three, Equiv.swap_apply_def, Perm.mul_apply,
      Complex.I_mul_I]
    ring_nf
    norm_num [Complex.I_sq]
