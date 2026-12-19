/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportCoherence

/-!
# Actual bicategory and pseudofunctors for binary composition transport

The tagged bicategory keeps each original object, Hom object and two-cell.
Its coherence is proved from the genuine original bicategory. The two
comparison pseudofunctors use precisely the supplied binary Isos.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Bicategory.CompositionTransport
variable {B : Type u} [Bicategory.{w,v} B]

namespace Obj
variable (d : Data (B := B))

/-- The actual transported bicategory, with all coherence laws derived from the original one. -/
instance bicategory : Bicategory.{w,v} (Obj d) where
  toCategoryStruct := categoryStruct d
  homCategory := homCategory d
  whiskerLeft := whiskerLeft d
  whiskerRight := whiskerRight d
  associator := associator d
  leftUnitor := leftUnitor d
  rightUnitor := rightUnitor d
  whiskerLeft_id := whiskerLeft_id d
  whiskerLeft_comp := whiskerLeft_comp d
  id_whiskerLeft := id_whiskerLeft d
  comp_whiskerLeft := comp_whiskerLeft d
  id_whiskerRight := id_whiskerRight d
  comp_whiskerRight := comp_whiskerRight d
  whiskerRight_id := whiskerRight_id d
  whiskerRight_comp := whiskerRight_comp d
  whisker_assoc := whisker_assoc d
  whisker_exchange := whisker_exchange d
  pentagon := pentagon d
  triangle := triangle d

end Obj

private abbrev k (d : Data (B := B)) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g ≅ (d.composition a b c).obj (f,g) := (d.comparison a b c).app (f,g)

private abbrev oldComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : a ⟶ c :=
  @CategoryStruct.comp B _ a b c f g

private theorem forgetAssociator (d : Data (B := B)) {a b c e : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (@Obj.associator B _ d ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨e⟩ f g h).hom =
      (k d ((d.composition a b c).obj (f,g)) h).inv ≫
        (k d f g).inv ▷ h ≫ (α_ f g h).hom ≫
        f ◁ (k d g h).hom ≫ (k d f ((d.composition b c e).obj (g,h))).hom := by
  change ((k d ((d.composition a b c).obj (f,g)) h).inv ≫ (k d f g).inv ▷ h) ≫
      ((α_ f g h).hom ≫ (f ◁ (k d g h).hom ≫
        (k d f ((d.composition b c e).obj (g,h))).hom)) = _
  simp only [Category.assoc]

private theorem liftWhiskerLeft (d : Data (B := B)) {a b c : B} (f : a ⟶ b)
    {g h : b ⟶ c} (η : g ⟶ h) :
    f ◁ η = (k d f g).hom ≫
      (@Obj.whiskerLeft B _ d ⟨a⟩ ⟨b⟩ ⟨c⟩ f g h η) ≫ (k d f h).inv := by
  have hh := @Obj.whiskerLeft_eq B _ d ⟨a⟩ ⟨b⟩ ⟨c⟩ f g h η
  change (d.composition a b c).map (𝟙 f,η) =
    (k d f g).inv ≫ f ◁ η ≫ (k d f h).hom at hh
  change f ◁ η = (k d f g).hom ≫ (d.composition a b c).map (𝟙 f,η) ≫ (k d f h).inv
  rw [hh]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem liftWhiskerRight (d : Data (B := B)) {a b c : B}
    {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    η ▷ h = (k d f h).hom ≫
      (@Obj.whiskerRight B _ d ⟨a⟩ ⟨b⟩ ⟨c⟩ f g η h) ≫ (k d g h).inv := by
  have hh := @Obj.whiskerRight_eq B _ d ⟨a⟩ ⟨b⟩ ⟨c⟩ f g η h
  change (d.composition a b c).map (η,𝟙 h) =
    (k d f h).inv ≫ η ▷ h ≫ (k d g h).hom at hh
  change η ▷ h = (k d f h).hom ≫ (d.composition a b c).map (η,𝟙 h) ≫ (k d g h).inv
  rw [hh]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem liftAssociator (d : Data (B := B)) {a b c e : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (α_ f g h).hom = (k d (oldComp (B := B) f g) h).hom ≫
      (@Obj.whiskerRight B _ d ⟨a⟩ ⟨c⟩ ⟨e⟩ (oldComp (B := B) f g) ((d.composition a b c).obj (f,g))
        (k d f g).hom h) ≫
      (@Obj.associator B _ d ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨e⟩ f g h).hom ≫
      (@Obj.whiskerLeft B _ d ⟨a⟩ ⟨b⟩ ⟨e⟩ f ((d.composition b c e).obj (g,h)) (oldComp (B := B) g h)
        (k d g h).inv) ≫ (k d f (oldComp (B := B) g h)).inv := by
  have hr := @Obj.whiskerRight_eq B _ d ⟨a⟩ ⟨c⟩ ⟨e⟩ (oldComp (B := B) f g)
    ((d.composition a b c).obj (f,g)) (k d f g).hom h
  have hl := @Obj.whiskerLeft_eq B _ d ⟨a⟩ ⟨b⟩ ⟨e⟩ f
    ((d.composition b c e).obj (g,h)) (oldComp (B := B) g h) (k d g h).inv
  change (d.composition a c e).map ((k d f g).hom,𝟙 h) =
    (k d (oldComp (B := B) f g) h).inv ≫ (k d f g).hom ▷ h ≫
      (k d ((d.composition a b c).obj (f,g)) h).hom at hr
  change (d.composition a b e).map (𝟙 f,(k d g h).inv) =
    (k d f ((d.composition b c e).obj (g,h))).inv ≫ f ◁ (k d g h).inv ≫
      (k d f (oldComp (B := B) g h)).hom at hl
  change (α_ f g h).hom = (k d (oldComp (B := B) f g) h).hom ≫
    (d.composition a c e).map ((k d f g).hom,𝟙 h) ≫
    (@Obj.associator B _ d ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨e⟩ f g h).hom ≫
    (d.composition a b e).map (𝟙 f,(k d g h).inv) ≫ (k d f (oldComp (B := B) g h)).inv
  rw [hr,hl,forgetAssociator]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Bicategory.hom_inv_whiskerRight_assoc,
    Bicategory.whiskerLeft_hom_inv, Category.comp_id]

private theorem forgetLeftUnitor (d : Data (B := B)) {a b : B} (f : a ⟶ b) :
    (@Obj.leftUnitor B _ d ⟨a⟩ ⟨b⟩ f).hom = (k d (𝟙 a) f).inv ≫ (λ_ f).hom := rfl

private theorem forgetRightUnitor (d : Data (B := B)) {a b : B} (f : a ⟶ b) :
    (@Obj.rightUnitor B _ d ⟨a⟩ ⟨b⟩ f).hom = (k d f (𝟙 b)).inv ≫ (ρ_ f).hom := rfl

private theorem liftLeftUnitor (d : Data (B := B)) {a b : B} (f : a ⟶ b) :
    (λ_ f).hom = (k d (𝟙 a) f).hom ≫
      (d.composition a a b).map (𝟙 (𝟙 a),𝟙 f) ≫
      (@Obj.leftUnitor B _ d ⟨a⟩ ⟨b⟩ f).hom := by
  have hi : (d.composition a a b).map (𝟙 (𝟙 a),𝟙 f) =
      𝟙 ((d.composition a a b).obj (𝟙 a,f)) := (d.composition a a b).map_id (𝟙 a,f)
  rw [hi,forgetLeftUnitor]
  simp only [Category.id_comp, Iso.hom_inv_id_assoc]

private theorem liftRightUnitor (d : Data (B := B)) {a b : B} (f : a ⟶ b) :
    (ρ_ f).hom = (k d f (𝟙 b)).hom ≫
      (d.composition a b b).map (𝟙 f,𝟙 (𝟙 b)) ≫
      (@Obj.rightUnitor B _ d ⟨a⟩ ⟨b⟩ f).hom := by
  have hi : (d.composition a b b).map (𝟙 f,𝟙 (𝟙 b)) =
      𝟙 ((d.composition a b b).obj (f,𝟙 b)) := (d.composition a b b).map_id (f,𝟙 b)
  rw [hi,forgetRightUnitor]
  simp only [Category.id_comp, Iso.hom_inv_id_assoc]

/-- Forget the tag using the exact original object and Hom maps, with the specified inverse compositor. -/
def forget (d : Data (B := B)) : Pseudofunctor (Obj d) B where
  obj a := a.value
  map f := f
  map₂ η := η
  map₂_id f := rfl
  map₂_comp η θ := rfl
  mapId a := Iso.refl (𝟙 a.value)
  mapComp {a b c} f g := (k d f g).symm
  map₂_whisker_left {a b c} f {g h} η := Obj.whiskerLeft_eq d f η
  map₂_whisker_right η h := Obj.whiskerRight_eq d η h
  map₂_associator f g h := forgetAssociator d f g h
  map₂_left_unitor {a b} f := by
    change (@Obj.leftUnitor B _ d a b f).hom = (k d (𝟙 a.value) f).inv ≫
      (@Bicategory.whiskerRight B _ a.value a.value b.value
        (𝟙 a.value) (𝟙 a.value) (𝟙 (𝟙 a.value)) f) ≫
      (@Bicategory.leftUnitor B _ a.value b.value f).hom
    rw [Bicategory.id_whiskerRight,Category.id_comp]
    exact forgetLeftUnitor d (a := a.value) (b := b.value) f
  map₂_right_unitor {a b} f := by
    change (@Obj.rightUnitor B _ d a b f).hom = (k d f (𝟙 b.value)).inv ≫
      (@Bicategory.whiskerLeft B _ a.value b.value b.value f
        (𝟙 b.value) (𝟙 b.value) (𝟙 (𝟙 b.value))) ≫
      (@Bicategory.rightUnitor B _ a.value b.value f).hom
    rw [Bicategory.whiskerLeft_id,Category.id_comp]
    exact forgetRightUnitor d (a := a.value) (b := b.value) f

/-- Tag the original objects and Hom maps using the exact supplied forward compositor. -/
def lift (d : Data (B := B)) : Pseudofunctor B (Obj d) where
  obj a := ⟨a⟩
  map f := f
  map₂ η := η
  map₂_id f := rfl
  map₂_comp η θ := rfl
  mapId a := Iso.refl (𝟙 a)
  mapComp f g := k d f g
  map₂_whisker_left {a b c} f {g h} η := liftWhiskerLeft d f η
  map₂_whisker_right η h := liftWhiskerRight d η h
  map₂_associator f g h := liftAssociator d f g h
  map₂_left_unitor {a b} f := liftLeftUnitor d f
  map₂_right_unitor {a b} f := liftRightUnitor d f

/-- Both directions keep every original two-cell literally. -/
theorem forget_map₂ (d : Data (B := B)) {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) :
    (forget d).map₂ η = η := rfl

/-- The forward comparison likewise keeps the original two-cell. -/
theorem lift_map₂ (d : Data (B := B)) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (lift d).map₂ η = η := rfl

end CategoryTheory.Bicategory.CompositionTransport
