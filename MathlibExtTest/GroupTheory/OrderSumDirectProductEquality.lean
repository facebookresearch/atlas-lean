/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OrderSumDirectProductEquality
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Tests for equality in the direct-product order-sum bound

The order sum is multiplicative for `C₂ × C₃`, and not for `C₂ × C₂`.
-/

namespace MathlibExtTest.GroupTheory.OrderSumDirectProductEquality

open MetaMathlibExt Group

example : sumOfElementOrders (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) =
    sumOfElementOrders (Multiplicative (ZMod 2)) * sumOfElementOrders (Multiplicative (ZMod 3)) :=
  (sumOfElementOrders_prod_eq_mul_iff_coprime _ _).mpr (by
    rw [Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card]
    norm_num)

example : sumOfElementOrders (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≠
    sumOfElementOrders (Multiplicative (ZMod 2)) * sumOfElementOrders (Multiplicative (ZMod 2)) := by
  rw [Ne, sumOfElementOrders_prod_eq_mul_iff_coprime, Fintype.card_multiplicative, ZMod.card]
  norm_num

end MathlibExtTest.GroupTheory.OrderSumDirectProductEquality
