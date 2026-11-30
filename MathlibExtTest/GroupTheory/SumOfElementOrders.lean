/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.SumOfElementOrders

open scoped BigOperators

private abbrev C₂ := Multiplicative (ZMod 2)

private theorem c2_univ : (Finset.univ : Finset C₂) = {1, Multiplicative.ofAdd 1} := by
  decide

private theorem c2_ne_one : (Multiplicative.ofAdd (1 : ZMod 2) : C₂) ≠ 1 := by
  decide

private theorem c2_order : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 :=
  (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one 2)

-- Independent computations: the trivial group contributes 1; C₂ contributes 1 + 2.
example : (∑ g : Multiplicative (ZMod 1), orderOf g) = 1 := by
  have h : (Finset.univ : Finset (Multiplicative (ZMod 1))) = {1} := by decide
  rw [h, Finset.sum_singleton, orderOf_one]

example : (∑ g : C₂, orderOf g) = 3 := by
  rw [c2_univ, Finset.sum_insert (by simpa using c2_ne_one.symm), Finset.sum_singleton,
    orderOf_one, c2_order]

-- For the totient sum the two contributions are instead 1 + 1.
private theorem c2_totient_sum : (∑ g : C₂, Nat.totient (orderOf g)) = 2 := by
  rw [c2_univ, Finset.sum_insert (by simpa using c2_ne_one.symm), Finset.sum_singleton,
    orderOf_one, c2_order]
  decide

-- Clients of the public API, without unfolding the definition.
private theorem c2_sum : Group.sumOfElementOrders C₂ = 3 := by
  rw [Group.sum_of_element_orders_eq_sum_erase_add_one C₂, c2_univ,
    Finset.erase_insert (by simpa using c2_ne_one.symm), Finset.sum_singleton, c2_order]

example : Group.sumOfElementOrders C₂ ≠ ∑ g : C₂, Nat.totient (orderOf g) := by
  rw [c2_sum, c2_totient_sum]
  decide

example : Group.sumOfElementOrders (Multiplicative (ZMod 1)) = 1 :=
  Group.sum_of_element_orders_eq_one_of_subsingleton _

example : 0 < Group.sumOfElementOrders C₂ :=
  Group.sum_of_element_orders_pos _
