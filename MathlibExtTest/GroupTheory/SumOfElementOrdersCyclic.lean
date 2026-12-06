/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Finite
import MathlibExt.GroupTheory.SumOfElementOrdersCyclic

open scoped BigOperators

-- For order four, the divisor 2 contributes 2 and the divisor 4 contributes 8.
-- Thus the check detects omitting the intermediate divisor or its totient weight.
example : Group.sumOfElementOrders (Multiplicative (ZMod 4)) = 11 := by
  rw [Group.sum_of_element_orders_eq_sum_divisors, Fintype.card_multiplicative, ZMod.card]
  decide +kernel

-- A cyclic group need not have more than one element.
example : Group.sumOfElementOrders (Multiplicative (ZMod 1)) = 1 := by
  rw [Group.sum_of_element_orders_eq_sum_divisors, Fintype.card_multiplicative, ZMod.card]
  decide +kernel
