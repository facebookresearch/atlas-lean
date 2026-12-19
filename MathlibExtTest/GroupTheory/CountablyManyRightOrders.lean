/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CountablyManyRightOrders

/-!
# Tests for right orders

Translation reflects as well as preserves a right order. On a one-element group the
constantly true relation is its unique right order.
-/

open MathlibExt.GroupTheory.CountablyManyRightOrdersKourovka16Problem51Wanted

example {G : Type*} [Group G] {r : G → G → Prop} (hr : r ∈ rightOrders G) (x y t : G) :
    r (x * t) (y * t) ↔ r x y := by
  exact ⟨fun h => by simpa using hr.2 _ _ t⁻¹ h, hr.2 x y t⟩

example (G : Type*) [Group G] [Subsingleton G] : rightOrders G = {fun _ _ => True} := by
  ext r
  constructor
  · intro hr
    change r = _
    funext x y
    apply propext
    rw [Subsingleton.elim y x]
    exact iff_true_intro (hr.1.refl x)
  · rintro (rfl : r = _)
    exact ⟨{ refl := fun _ => trivial, trans := fun _ _ _ _ _ => trivial,
             antisymm := fun x y _ _ => Subsingleton.elim x y,
             total := fun _ _ => Or.inl trivial }, fun _ _ _ _ => trivial⟩

-- Specializing the theorem to a fixed group recovers the finite-or-uncountable dichotomy.
example (G : Type) [Group G] (hc : (rightOrders G).Countable) : (rightOrders G).Finite := by
  by_contra hi
  exact existsCountablyInfinitelyRightOrderable_refuted ⟨G, inferInstance, hc, hi⟩
