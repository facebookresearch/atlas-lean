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

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.HeterogeneousBruhat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A nontrivial rational Bruhat input and the zero-ring unequal empty-index inverse edge. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix
namespace HeterogeneousBruhatEdges
open Matrix.GeneralLinearEquiv

private def rationalLower : Matrix.GeneralLinearEquiv (Fin 2) (Fin 2) ℚ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by
    rewrite [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  inv_val := by
    rewrite [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num

example : Nonempty (HeterogeneousBruhatDecomposition rationalLower) :=
  nonempty_heterogeneousBruhatDecomposition rationalLower

example : rationalLower =
    ((ofGL ((heterogeneousBruhatDecomposition rationalLower).left : GL (Fin 2) ℚ)).trans
      (monomialEquiv (heterogeneousBruhatDecomposition rationalLower).weights
        (heterogeneousBruhatDecomposition rationalLower).perm)).trans
      (ofGL ((heterogeneousBruhatDecomposition rationalLower).right : GL (Fin 2) ℚ)) :=
  (heterogeneousBruhatDecomposition rationalLower).factorization

private def unequalZeroRing : Matrix.GeneralLinearEquiv (Fin 0) (Fin 1) (ZMod 1) where
  val := 0
  inv := 0
  val_inv := Subsingleton.elim _ _
  inv_val := Subsingleton.elim _ _

example : unequalZeroRing.val * unequalZeroRing.inv = 1 := unequalZeroRing.val_inv
example : unequalZeroRing.inv * unequalZeroRing.val = 1 := unequalZeroRing.inv_val
example : Fintype.card (Fin 0) ≠ Fintype.card (Fin 1) := by decide

end HeterogeneousBruhatEdges
