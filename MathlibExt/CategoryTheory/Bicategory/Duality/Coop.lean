/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Duality.Co

/-!
# The bi-dual bicategory `Coop B`

`Coop B` is `B` with both 1-cells and 2-cells reversed (`B^{co op}`).
Direct construction: objects/1-cells/2-cells are defeq `B`'s, no wrappers.
`f≫g` in `Coop` is `g≫f` in `B`; `(f⟶g)` in `Coop` is `(g'⟶f')` in `B`.

* Whiskerings swap: `f◁η` in `Coop` is `η▷f'` in `B`
* Associator: double flip keeps `hom` as `hom` with reversed args
* Unitors swap and invert: `λ` is `ρ⁻¹`

Hom is plain `def` (semireducible, opaque to typeclass search but `rfl`);
`homCategory` registered before `Bicategory`. Involutive `Coop (Coop B)=B` defeq.

## Main definitions
* `Coop`, `Coop.bicategory`
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w v u

/-- `Coop B` is `B` with both the 1-cells and the 2-cells reversed. -/
def Coop : Type u → Type u
  | B => B

namespace Coop

variable {B : Type u}

/-- View an object of `B` in `Coop B`. -/
@[reducible] def of (a : B) : Coop B := a

/-- View an object of `Coop B` in `B`. -/
@[reducible] def unob (a : Coop B) : B := a

section BicategoryCoop

variable [Bicategory.{w, v} B]

/-- 1-cells of `Coop B`: `B`'s, reversed.  Plain `def` for diamond avoidance. -/
def CoopHom (a b : Coop B) : Type v :=
  @Quiver.Hom B Bicategory.toCategoryStruct.toQuiver (unob b) (unob a)

/-- View a 1-cell of `Coop B` as a 1-cell of `B`, reversed. -/
@[reducible] def toB {a b : Coop B} (f : CoopHom a b) :
    @Quiver.Hom B Bicategory.toCategoryStruct.toQuiver (unob b) (unob a) :=
  f

/-- Category structure on `Coop B`: identities are those of `B`, composition reverses. -/
instance categoryStruct : CategoryStruct.{v} (Coop B) where
  Hom a b := CoopHom a b
  id a := 𝟙 (unob a)
  comp f g := (toB g ≫ toB f : _)

/-- Hom-category of `Coop B`: 2-cells are `B`'s reversed, vertical composition reversed. -/
instance homCategory (a b : Coop B) : Category.{w} (a ⟶ b) where
  Hom f g := toB g ⟶ toB f
  id f := 𝟙 (toB f)
  comp η θ := θ ≫ η
  id_comp _ := Category.comp_id _
  comp_id _ := Category.id_comp _
  assoc _ _ _ := (Category.assoc _ _ _).symm

/-! ### Re-bracketed coherence helpers

`Coop`'s vertical composition is reversed, so `x ≫ y ≫ z` in `Coop B` is `(z ≫ y) ≫ x`
in `B`: every three-factor axiom arrives left-bracketed and with factors in the other
order.  Each lemma below is one `simp` from a Mathlib lemma, stated in `B` and consumed
with `exact` because constraint fields are anonymous `Iso` constructors.
-/

variable {w₁ x₁ y₁ z₁ : B}

/-- `Coop` `id_whiskerLeft` = `B` `whiskerRight_id`. Private helper. -/
private theorem whiskerRight_id_lb {f g : w₁ ⟶ x₁} (η : f ⟶ g) :
    η ▷ 𝟙 x₁ = ((ρ_ f).hom ≫ η) ≫ (ρ_ g).inv := by
  rw [Category.assoc]
  exact Bicategory.whiskerRight_id η

/-- `Coop` `whiskerRight_id` = `B` `id_whiskerLeft`. Private helper. -/
private theorem id_whiskerLeft_lb {f g : w₁ ⟶ x₁} (η : f ⟶ g) :
    𝟙 w₁ ◁ η = ((λ_ f).hom ≫ η) ≫ (λ_ g).inv := by
  rw [Category.assoc]
  exact Bicategory.id_whiskerLeft η

/-- `Coop`'s `comp_whiskerLeft` is `B`'s `whiskerRight_comp`. Private. -/
private theorem whiskerRight_comp_lb {f g : w₁ ⟶ x₁} (η : f ⟶ g) (h : x₁ ⟶ y₁)
    (i : y₁ ⟶ z₁) :
    η ▷ (h ≫ i) = ((α_ f h i).inv ≫ (η ▷ h) ▷ i) ≫ (α_ g h i).hom := by
  rw [Category.assoc]
  exact Bicategory.whiskerRight_comp η h i

/-- `Coop`'s `whiskerRight_comp` is `B`'s `comp_whiskerLeft`. Private. -/
private theorem comp_whiskerLeft_lb (f : w₁ ⟶ x₁) (g : x₁ ⟶ y₁) {h h' : y₁ ⟶ z₁}
    (η : h ⟶ h') :
    (f ≫ g) ◁ η = ((α_ f g h).hom ≫ f ◁ g ◁ η) ≫ (α_ f g h').inv := by
  rw [Category.assoc]
  exact Bicategory.comp_whiskerLeft f g η

/-- `Coop`'s `whisker_assoc` is `Bicategory.whisker_assoc_symm`. Private. -/
private theorem whisker_assoc_lb (f : w₁ ⟶ x₁) {g g' : x₁ ⟶ y₁} (η : g ⟶ g')
    (h : y₁ ⟶ z₁) :
    f ◁ η ▷ h = ((α_ f g h).inv ≫ (f ◁ η) ▷ h) ≫ (α_ f g' h).hom := by
  rw [Category.assoc]
  exact Bicategory.whisker_assoc_symm f η h

/-- `Coop`'s `pentagon` is `B`'s pentagon with the four 1-cells reversed. Private. -/
private theorem pentagon_lb {u₁ : B} (f : u₁ ⟶ w₁) (g : w₁ ⟶ x₁) (h : x₁ ⟶ y₁)
    (i : y₁ ⟶ z₁) :
    ((α_ f g h).hom ▷ i ≫ (α_ f (g ≫ h) i).hom) ≫ f ◁ (α_ g h i).hom
      = (α_ (f ≫ g) h i).hom ≫ (α_ f g (h ≫ i)).hom := by
  rw [Category.assoc]
  exact Bicategory.pentagon f g h i

/-- The bi-dual `Bᶜᵒᵒᵖ`: both 1-cells and 2-cells reversed.

Constraint isomorphisms are built field by field rather than by `.symm`: an `Iso` in
`Coop B`'s hom-category has a different structure from one in `B`'s, so `.symm` would
have the right endpoints but wrong type.  Associator fields are *not* crossed, while
unitors swap `λ`/`ρ` and flip `hom`/`inv`. -/
instance bicategory : Bicategory.{w, v} (Coop B) where
  homCategory := homCategory
  whiskerLeft f _ _ η := η ▷ toB f
  whiskerRight η h := toB h ◁ η
  associator f g h :=
    { hom := (α_ (toB h) (toB g) (toB f)).hom
      inv := (α_ (toB h) (toB g) (toB f)).inv
      hom_inv_id := (α_ (toB h) (toB g) (toB f)).inv_hom_id
      inv_hom_id := (α_ (toB h) (toB g) (toB f)).hom_inv_id }
  leftUnitor f :=
    { hom := (ρ_ (toB f)).inv
      inv := (ρ_ (toB f)).hom
      hom_inv_id := (ρ_ (toB f)).hom_inv_id
      inv_hom_id := (ρ_ (toB f)).inv_hom_id }
  rightUnitor f :=
    { hom := (λ_ (toB f)).inv
      inv := (λ_ (toB f)).hom
      hom_inv_id := (λ_ (toB f)).hom_inv_id
      inv_hom_id := (λ_ (toB f)).inv_hom_id }
  whiskerLeft_id f g := Bicategory.id_whiskerRight (toB g) (toB f)
  whiskerLeft_comp f _ _ _ η θ := Bicategory.comp_whiskerRight θ η (toB f)
  id_whiskerLeft := by
    intros
    exact whiskerRight_id_lb _
  comp_whiskerLeft := by
    intros
    exact whiskerRight_comp_lb _ _ _
  id_whiskerRight f g := Bicategory.whiskerLeft_id (toB g) (toB f)
  comp_whiskerRight η θ i := Bicategory.whiskerLeft_comp (toB i) θ η
  whiskerRight_id := by
    intros
    exact id_whiskerLeft_lb _
  whiskerRight_comp := by
    intros
    exact comp_whiskerLeft_lb _ _ _
  whisker_assoc := by
    intros
    exact whisker_assoc_lb _ _ _
  whisker_exchange η θ := Bicategory.whisker_exchange θ η
  pentagon := by
    intros
    exact pentagon_lb _ _ _ _
  triangle f g := Bicategory.triangle_assoc_comp_right_inv (toB g) (toB f)

end BicategoryCoop

end Coop

end CategoryTheory
