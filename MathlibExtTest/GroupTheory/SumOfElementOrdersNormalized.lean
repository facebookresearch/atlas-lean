/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.GroupTheory.SumOfElementOrdersNormalized

private abbrev C₂ := Multiplicative (ZMod 2)

-- The two element orders sum to 3; the denominator is 4, not 2 or 3.
-- The nonintegral result also rules out doing the division in ℕ before casting.
example : Group.squareNormalizedSumOfElementOrders C₂ = (3 : ℚ) / 4 := by
  have hcard : Fintype.card C₂ = 2 :=
    (Fintype.card_multiplicative (ZMod 2)).trans (ZMod.card 2)
  have hsum : Group.sumOfElementOrders C₂ = 3 :=
    Group.sum_of_element_orders_eq_three_of_card_eq_two C₂ hcard
  norm_num [Group.squareNormalizedSumOfElementOrders, hcard, hsum]

example : Group.squareNormalizedSumOfElementOrders (Multiplicative (ZMod 1)) = 1 :=
  Group.square_normalized_sum_of_element_orders_eq_one_of_subsingleton _
