/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedEisensteinCubics

open Polynomial

-- In contrast to X³+22, no translate of X³+19 is Eisenstein at three.
example : ¬∃ a : ℤ, ((X + C a) ^ 3 + C 19 : ℤ[X]).IsEisensteinAt (Ideal.span {(3 : ℤ)}) :=
  fun h ↦ (by decide : ¬((3 ≠ 3 ∧ (3 : ℤ) ∣ 19 ∧ ¬(3 : ℤ) ^ 2 ∣ 19) ∨
    (3 = 3 ∧ (19 : ℤ) % 9 ≠ 0 ∧ (19 : ℤ) % 9 ≠ 1 ∧ (19 : ℤ) % 9 ≠ 8)))
    ((exists_shift_eisenstein_cubic_iff 19 (by decide : Nat.Prime 3)).mp h)

example : ((X + C (-1)) ^ 3 + C 22 : ℤ[X]).IsEisensteinAt (Ideal.span {(3 : ℤ)}) :=
  eisenstein_shifts_cubic_twenty_two.2.2
