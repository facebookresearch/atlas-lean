/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.HComp
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.RightTransport

/-!
# Right-adjoint transport and rotation of native mates

Both formulas retain the chosen adjunction units and counits. They express
native mate transport and the two original Hom bijections directly.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

variable {C : Type u} [Bicategory.{w, v} C]
  {a b c d : C} {l₁ : a ⟶ b} {r₁ r₁' : b ⟶ a}
  {l₂ : c ⟶ d} {r₂ : d ⟶ c} {g : a ⟶ c} {h : b ⟶ d}

/-- Transport of the first right adjoint prefixes the mate by the actual
transport Iso; the original second adjunction and both cap pairs are retained. -/
theorem mateEquiv_ofIsoRight (J₁ : l₁ ⊣ r₁) (J₂ : l₂ ⊣ r₂) (i : r₁' ≅ r₁)
    (M : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv (J₁.ofIsoRight i) J₂ M = i.hom ▷ g ≫ mateEquiv J₁ J₂ M := by
  simp only [mateEquiv_apply, Adjunction.homEquiv₁_apply, Adjunction.ofIsoRight,
    comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]

/-- A native mate is the original left Hom bend followed by the original
right Hom bend, with its source associator retained explicitly. -/
theorem mateEquiv_homEquiv_rotation (J₁ : l₁ ⊣ r₁) (J₂ : l₂ ⊣ r₂)
    (M : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv J₁ J₂ M =
      J₂.homEquiv₂ ((α_ r₁ g l₂).hom ≫ J₁.homEquiv₁ M) := by
  rw [mateEquiv_apply', Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_apply]
  bicategory

end CategoryTheory.Bicategory
