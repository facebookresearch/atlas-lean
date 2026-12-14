/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicOrderSumPrimePower
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the prime-power formula for the cyclic order sum

The cyclic group of order `4` has order sum `11`.
-/

namespace MathlibExtTest.GroupTheory.CyclicOrderSumPrimePower

open MetaMathlibExt Group

example : sumOfElementOrders (Multiplicative (ZMod 4)) = 11 := by
  have h := succ_mul_sumOfElementOrders_of_card_eq_prime_pow (G := Multiplicative (ZMod 4))
    Nat.prime_two (a := 2) (by norm_num) (by rw [Fintype.card_multiplicative, ZMod.card]; norm_num)
  omega

end MathlibExtTest.GroupTheory.CyclicOrderSumPrimePower
