/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace OpenConjecturesTest.NumberTheory.FiniteSearch

theorem product_insert_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) (s : Finset α) (t : Finset β) :
    (insert a s) ×ˢ t = ({a} : Finset α) ×ˢ t ∪ s ×ˢ t := by
  ext p
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union, or_and_right]

theorem product_insert_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (b : β) (t : Finset β) :
    s ×ˢ (insert b t) = s ×ˢ ({b} : Finset β) ∪ s ×ˢ t := by
  ext p
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union, and_or_left]

end OpenConjecturesTest.NumberTheory.FiniteSearch
