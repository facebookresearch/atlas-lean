/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.SecretSharing.SpanProgramChangeOfBasis
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-! # Regression checks for change of basis in monotone span programs

Over `ZMod 2`, the two-out-of-two program gives party `false` the coin `r` and party `true` the
sum `z + r`. Multiplying its matrices on the right by `R = [[1, 0], [1, 1]]`, whose first row is
`e₁` and whose determinant is `1`, gives the program with the two rows swapped, so the theorem
shows the two programs equivalent. The identity matrix gives every program back. -/

open Cslib.Crypto.Protocols.SecretSharing
open Matrix

private abbrev K := ZMod 2

-- The false party receives `r`; the true party receives `z + r`.
private def twoOfTwo : MonotoneSpanProgram K Bool 1 where
  rows _ := 1
  matrix p _ := ![if p then 1 else 0, 1]

-- The two rows swapped: the false party receives `z + r`, the true party `r`.
private def swapped : MonotoneSpanProgram K Bool 1 where
  rows _ := 1
  matrix p _ := ![if p then 0 else 1, 1]

private def R : Matrix (Fin 2) (Fin 2) K := !![1, 0; 1, 1]

private theorem R_isUnit : IsUnit R := by
  rw [isUnit_iff_isUnit_det, R, det_fin_two_of]
  norm_num

private theorem R_row : R 0 = Pi.single 0 1 := by
  funext j
  fin_cases j <;> rfl

-- Multiplying by `R` adds the coin column to the secret column, which swaps the two rows.
private theorem swapped_eq :
    swapped = ⟨twoOfTwo.rows, fun p => twoOfTwo.matrix p * R⟩ := by
  change MonotoneSpanProgram.mk _ _ = MonotoneSpanProgram.mk _ _
  congr 1
  funext p i j
  fin_cases i
  fin_cases j <;> cases p <;> decide

-- The swapped program is equivalent to the two-out-of-two program.
example : twoOfTwo.ShareLawEquivalent swapped := by
  rw [swapped_eq]
  exact twoOfTwo.shareLawEquivalent_mul_right R R_isUnit R_row

-- The identity matrix gives back an equivalent copy of any program.
example {F Party : Type*} [Field F] [Fintype F] {d : ℕ} (P : MonotoneSpanProgram F Party d) :
    P.ShareLawEquivalent
      ⟨P.rows, fun p => P.matrix p * (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F)⟩ :=
  P.shareLawEquivalent_mul_right 1 isUnit_one (by
    funext j
    exact (Matrix.one_apply (i := (0 : Fin (d + 1))) (j := j) (α := F)).trans
      (by simp [Pi.single_apply, eq_comm]))
