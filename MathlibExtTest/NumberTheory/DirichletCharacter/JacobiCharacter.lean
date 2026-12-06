/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DirichletCharacter.JacobiCharacter
import Mathlib.Tactic.NormNum.LegendreSymbol

open DirichletCharacter

private theorem jacobi15_neg_one : jacobiCharacter 15 ((-1 : ℤ) : ZMod 15) = -1 := by
  rw [jacobiCharacter_intCast]
  norm_num

private theorem jacobi15_nonunit : jacobiCharacter 15 ((3 : ℕ) : ZMod 15) = 0 := by
  rw [jacobiCharacter_natCast]
  norm_num

-- A positive odd modulus need not be squarefree.
private theorem jacobi9_two : jacobiCharacter 9 ((2 : ℕ) : ZMod 9) = 1 := by
  rw [jacobiCharacter_natCast]
  norm_num

private theorem jacobi15_squared : (jacobiCharacter 15) ^ 2 = 1 :=
  (isQuadratic_jacobiCharacter 15).sq_eq_one

-- Mathlib's even-denominator convention still vanishes on nonunits.
private theorem jacobi6_nonunit : jacobiCharacter 6 ((2 : ℕ) : ZMod 6) = 0 := by
  rw [jacobiCharacter_natCast]
  norm_num
