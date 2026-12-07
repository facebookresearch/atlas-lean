/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.EqToHom

@[expose] public section

/-!
# Functorial maps with both actual heterogeneous endpoints

Both endpoint equations and the entire arrow are retained. This exposes the
dependent map congruence without reducing a concrete large object family.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
universe c d h j

namespace CategoryTheory.Functor

/-- A functor retains the full heterogeneous arrow under both supplied endpoint equalities. -/
theorem map_heq_of_endpoints {A : Type c} {B : Type d}
    [Category.{h} A] [Category.{j} B] (J : A ⥤ B)
    {X Y X' Y' : A} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : HEq f f') :
    HEq (J.map f) (J.map f') := by
  cases hX
  cases hY
  cases hf
  rfl

/-- Actual mapped component equations give the complete heterogeneous composition equation. -/
theorem comp_heq_of_mapped_components {A : Type c} {B : Type d}
    [Category.{h} A] [Category.{j} B] (J : A ⥤ B)
    {S₀ S₁ S₂ S₂c : A} {X₀ X₁ X₂ X₂c : B}
    (f₀ : S₀ ⟶ S₁) (f₁ : S₁ ⟶ S₂) (fc : S₀ ⟶ S₂c)
    (α : X₀ ⟶ X₁) (β : X₁ ⟶ X₂) (γ : X₀ ⟶ X₂c)
    (h₀ : X₀ = J.obj S₀) (h₁ : X₁ = J.obj S₁) (h₂ : X₂ = J.obj S₂)
    (hS : S₂c = S₂) (hα : HEq α (J.map f₀)) (hβ : HEq β (J.map f₁))
    (hγ : HEq γ (J.map fc)) (hf : HEq fc (f₀ ≫ f₁)) : HEq γ (α ≫ β) := by
  have hm := map_heq_of_endpoints J rfl hS hf
  have hc := heq_comp h₀ h₁ h₂ hα hβ
  exact hγ.trans (hm.trans ((heq_of_eq (J.map_comp f₀ f₁)).trans hc.symm))

end CategoryTheory.Functor
