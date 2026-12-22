/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SignedFibersOfTheShiftedSquareRootSplit

open Polynomial

example :
    let prime43 : Fact (Nat.Prime 43) := ⟨by decide⟩
    (GCDMonoid.gcd ((X - C 9) ^ 21 + 1 : (ZMod 43)[X]) ((X + C 9) ^ 21 - 1)).natDegree = 11 := by
  intro prime43
  have h := (MetaMathlibExt.signed_fibers_of_the_shifted_square_root_split
    43 (by decide) 9 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl)).2.2.1
  have c1 : quadraticChar (ZMod 43) (-2 * 9) = 1 :=
    (quadraticChar_eq_pow_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide : (-2 * 9 : ZMod 43) ≠ 0)).trans (by decide)
  have c2 : quadraticChar (ZMod 43) (2 * 9) = -1 :=
    (quadraticChar_eq_pow_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide : (2 * 9 : ZMod 43) ≠ 0)).trans (by decide)
  rw [c1, c2] at h
  norm_num at h
  omega
