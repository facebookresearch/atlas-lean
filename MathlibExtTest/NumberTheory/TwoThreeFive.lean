/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoThreeFive

-- 16+9=25 is the solution with an even first exponent.
example : 2 ^ 4 + 3 ^ 2 = 5 ^ 2 :=
  (Nat.two_pow_add_three_pow_eq_five_pow (by decide) (by decide) (by decide)).mpr (Or.inr rfl)

example (a b c : ℕ) (ha : 4 < a) (hb : 0 < b) (hc : 0 < c) : 2 ^ a + 3 ^ b ≠ 5 ^ c := by
  intro h
  have H := (Nat.two_pow_add_three_pow_eq_five_pow (by omega) hb hc).mp h
  simp only [Prod.mk.injEq] at H
  omega
