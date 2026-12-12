/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.ForbiddenSublattices

/-!
# Tests for the sublattices `M₃` and `N₅`

Through the identity embeddings, `M₃` fails the first distributive law and `N₅` is not modular.
`M₃` is modular, so `N₅` does not embed into it, and neither embeds into the distributive lattice
`ℕ`.
-/

@[expose] public section

namespace MathlibExtTest.Order.ForbiddenSublattices

open MathlibExt.Order.ForbiddenSublattices

-- `M₃` embeds into itself, so it fails the first distributive law.
example : ¬ ∀ x y z : M₃, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z :=
  (not_distrib_not_modular_iff_embeds M₃).1.2 (Or.inl ⟨LatticeHom.id M₃, fun _ _ h => h⟩)

-- `N₅` embeds into itself, so it fails the second distributive law and is not modular.
example : (¬ ∀ x y z : N₅, x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z)) ∧ ¬ IsModularLattice N₅ :=
  ⟨(not_distrib_not_modular_iff_embeds N₅).2.1.2 (Or.inr ⟨LatticeHom.id N₅, fun _ _ h => h⟩),
    (not_distrib_not_modular_iff_embeds N₅).2.2.2 ⟨LatticeHom.id N₅, fun _ _ h => h⟩⟩

-- `M₃` is modular, so `N₅` does not embed into it.
example : ¬ ∃ f : LatticeHom N₅ M₃, Function.Injective f := fun h =>
  (not_distrib_not_modular_iff_embeds M₃).2.2.2 h ⟨fun {x} y {z} => by
    cases x <;> cases y <;> cases z <;> decide⟩

-- `ℕ` is a distributive lattice, so neither `M₃` nor `N₅` embeds into it.
example : ¬ ((∃ f : LatticeHom M₃ ℕ, Function.Injective f) ∨
    ∃ f : LatticeHom N₅ ℕ, Function.Injective f) := fun h =>
  (not_distrib_not_modular_iff_embeds ℕ).1.2 h fun x y z => inf_sup_left x y z

end MathlibExtTest.Order.ForbiddenSublattices
