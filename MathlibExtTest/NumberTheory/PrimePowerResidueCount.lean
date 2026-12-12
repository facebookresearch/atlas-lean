/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePowerResidueCount

example : Nat.card {x : ZMod 7 // x ^ 3 = 6} = 3 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (ZMod.card_pow_eq_prime (by decide : 0 < 3) (6 : ZMod 7)).trans (by decide +revert)

#print axioms ZMod.card_pow_eq_prime
