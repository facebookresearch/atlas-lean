/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.IsotypicRegularModule

/-! # Tests for the isotypic components of the regular module -/

open MathlibExt.RingTheory

variable {F A : Type} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  (hss : ∀ (M : Type) [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]
    [FiniteDimensional F M], ∃ (ι : Type) (S : ι → Type) (_ : ∀ i, AddCommGroup (S i))
      (_ : ∀ i, Module A (S i)), (∀ i, IsSimpleModule A (S i)) ∧
        Nonempty (M ≃ₗ[A] Π₀ i, S i))

include hss

-- The whole algebra is the internal direct sum of a set of isotypic components.
example : ∃ s ⊆ isotypicComponents A A, sSupIndep s ∧ sSup s = ⊤ :=
  (isotypicComponents_regular_module F hss).2 ⊤ inferInstance

-- The zero ideal is not an isotypic component.
example : (⊥ : Ideal A) ∉ isotypicComponents A A := fun h ↦
  ((isotypicComponents_regular_module F hss).1 ⊥ |>.mp h).2.1 rfl
