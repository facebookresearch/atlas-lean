/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GlynnPermanent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open Matrix Finset

namespace GlynnPermanentTest

-- For a 2 by 2 matrix there is only one free sign. This symbolic test checks the row/column
-- convention: the two factors for the positive sign are the two column sums.
private lemma two_rows {R : Type*} [CommRing R] (a b c d : R) :
    2 * (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R).permanent =
      (a + c) * (b + d) - (a - c) * (b - d) := by
  have h := Matrix.permanent_glynn_sign_formula (n := 1) (!![a, b; c, d])
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ congrArg f (Subsingleton.elim _ _) }
  rw [← e.sum_comp] at h
  simp [e, Fin.prod_univ_two, Fin.sum_univ_two] at h
  linear_combination h

-- The two signed terms for [[2,-1],[3,4]] are 15 and -5, not 15 and +5.
example : (!![(2 : ℤ), -1; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ).permanent = 5 := by
  have h := two_rows (2 : ℤ) (-1) 3 4
  omega

-- Modulo four the sign formula is still valid, but its power of two cannot be canceled:
-- distinct permanents 1 and 3 yield the same doubled result.
example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 4) := diagonal ![1, 1]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 4) := diagonal ![3, 1]
    A.permanent ≠ B.permanent ∧ 2 * A.permanent = 2 * B.permanent := by
  intro A B
  simp only [A, B, permanent_diagonal, Fin.prod_univ_two]
  decide

-- A single row has no free signs and no factor of two.
example {R : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) : A.permanent = A 0 0 := by
  have h := Matrix.permanent_glynn_sign_formula (n := 0) A
  rw [pow_zero, one_mul] at h
  rw [h]
  simp

end GlynnPermanentTest
