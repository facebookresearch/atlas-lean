/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeOrderRepetendRemainders

/-! # The shifted order-three remainder orbit modulo seven -/

open MetaMathlibExt

private theorem order_two_mod_seven : orderOf (2 : ZMod 7) = 3 :=
  orderOf_eq_prime (by decide) (by decide)

example : (Finset.Icc 2 (7 - 1)).filter (fun a : ℕ => orderOf (a : ZMod 7) = 3) = {2, 4} := by
  rw [← long_division_remainders_erase_one_eq_small_bases 7 3 2 2 (by decide) (by decide)
    order_two_mod_seven (Or.inr ⟨by decide, order_two_mod_seven⟩)]
  decide
