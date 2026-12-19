/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.LinearDerangement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

open Finset Matrix

-- In dimension zero the unique invertible matrix is a derangement.
example (K : Type*) [Field K] [Fintype K] :
    (Nat.card {g : GeneralLinearGroup (Fin 0) K //
      IsUnit ((g : Matrix (Fin 0) (Fin 0) K) - 1)} : ℚ) /
        Nat.card (GeneralLinearGroup (Fin 0) K) = 1 := by
  rw [GeneralLinearGroup.proportion_isUnit_sub_one]; simp

-- The fraction in the binary 3-space is 48/168, not 48/512.
example : let V := Fin 3 → ZMod 2
    (Nat.card {g : V ≃ₗ[ZMod 2] V // ∀ v, g v = v → v = 0} : ℚ) /
      Nat.card (V ≃ₗ[ZMod 2] V) = 2 / 7 := by
  dsimp only
  rw [LinearEquiv.proportion_fixedFree (ZMod 2) (Fin 3 → ZMod 2), Module.finrank_fin_fun]
  norm_num [sum_range_succ, prod_range_succ, ZMod.card]

-- The formula also applies to non-prime field orders.
example (K : Type*) [Field K] [Fintype K] (h : Fintype.card K = 4) :
    (Nat.card {g : GeneralLinearGroup (Fin 2) K //
      IsUnit ((g : Matrix (Fin 2) (Fin 2) K) - 1)} : ℚ) /
        Nat.card (GeneralLinearGroup (Fin 2) K) = 31 / 45 := by
  rw [GeneralLinearGroup.proportion_isUnit_sub_one, h]
  norm_num [sum_range_succ, prod_range_succ]

-- Independently enumerate the sixteen binary 2-by-2 matrices. Six have nonzero determinant;
-- of these precisely two also have nonzero determinant after subtracting the identity.
private abbrev BinaryPlane := Matrix (Fin 2) (Fin 2) (ZMod 2)
private def det2 (a : BinaryPlane) := a 0 0 * a 1 1 - a 0 1 * a 1 0

example (a : BinaryPlane) : IsUnit a ↔ det2 a ≠ 0 := by
  rw [isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero]; rfl

example : (univ.filter fun a : BinaryPlane => det2 a ≠ 0).card = 6 ∧
    (univ.filter fun a : BinaryPlane => det2 a ≠ 0 ∧ det2 (a - 1) ≠ 0).card = 2 := by
  decide +kernel
