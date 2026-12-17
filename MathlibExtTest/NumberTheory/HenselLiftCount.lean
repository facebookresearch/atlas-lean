/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HenselLiftCount

open Finset Polynomial

-- A singular root of X² mod 3 has all three lifts modulo 9.
example : (univ.filter fun t : ZMod 3 => (3 : ℤ)^2 ∣ (X^2 : ℤ[X]).eval (0+3^1*t.val)).card = 3 := by
  have h := card_hensel_lift_digits (p := 3) (X^2) 0 (by decide : 0 < 1) (by simp)
  simpa using h
