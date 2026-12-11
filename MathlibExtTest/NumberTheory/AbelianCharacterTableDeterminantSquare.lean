/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbelianCharacterTableDeterminantSquare

open MetaMathlibExt Matrix

example (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (e : G ≃ AddChar G ℂ)
    (h : Nat.card {g : G // -g = g} = Fintype.card G) :
    (Matrix.of (fun i j ↦ e i j)).det ^ 2 = (Fintype.card G : ℂ) ^ Fintype.card G := by
  simpa only [h, Nat.sub_self, Nat.zero_div, pow_zero, one_mul] using
    abelian_character_table_determinant_square G e
