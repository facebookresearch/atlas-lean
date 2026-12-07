/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.HomCategoryTransport.Naturality

/-!
# The complete bicategory on the specified Hom categories

The three-variable natural associator gives all sliced whiskering laws.
Five actual four-fold counit charts identify the native pentagon with
the original pentagon. The triangle retains the separate counit from
the native identity to the original identity. All twelve fields are
derived before the native bicategory instance is installed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe uB vB wB vH wH

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.HomCategoryTransport

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {H : B → B → Type vH} [∀ a b, Category.{wH} (H a b)]
variable (d : Data H)

namespace Obj

/-- The last-variable slice of the full natural associator gives composite left whiskering. -/
theorem comp_whiskerLeft {a b c e : Obj d} (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ e} (η : h ⟶ h') :
    whiskerLeft d (f ≫ g) η =
      (associator d f g h).hom ≫ whiskerLeft d f (whiskerLeft d g η) ≫
        (associator d f g h').inv := by
  have hn := (NatIso.naturality_2 (associatorNatIso d a b c e)
    (show ((f, g), h) ⟶ ((f, g), h') from ((𝟙 f, 𝟙 g), η))).symm
  have ha : (associatorNatIso d a b c e).hom.app ((f, g), h) = (associator d f g h).hom :=
    congrArg Iso.hom (associatorNatIso_app d f g h)
  have hb : (associatorNatIso d a b c e).inv.app ((f, g), h') = (associator d f g h').inv :=
    congrArg Iso.inv (associatorNatIso_app d f g h')
  rw [ha, hb] at hn
  dsimp only [leftIteration, rightIteration, Functor.comp_map, Functor.prod_map, Functor.id_map,
    CategoryTheory.prod.associator_map, Prod.mkHom] at hn
  have hid : (composition d a.value b.value c.value).map
      (show (f, g) ⟶ (f, g) from (𝟙 f, 𝟙 g)) = 𝟙 (f ≫ g) :=
    (composition d a.value b.value c.value).map_id (f, g)
  rw [hid] at hn
  exact hn

/-- The first-variable slice retains both native right whiskerings. -/
theorem whiskerRight_comp {a b c e : Obj d} {f f' : a ⟶ b} (η : f ⟶ f')
    (g : b ⟶ c) (h : c ⟶ e) :
    whiskerRight d η (g ≫ h) =
      (associator d f g h).inv ≫ whiskerRight d (whiskerRight d η g) h ≫
        (associator d f' g h).hom := by
  have hn := (NatIso.naturality_1 (associatorNatIso d a b c e)
    (show ((f, g), h) ⟶ ((f', g), h) from ((η, 𝟙 g), 𝟙 h))).symm
  have ha : (associatorNatIso d a b c e).inv.app ((f, g), h) = (associator d f g h).inv :=
    congrArg Iso.inv (associatorNatIso_app d f g h)
  have hb : (associatorNatIso d a b c e).hom.app ((f', g), h) = (associator d f' g h).hom :=
    congrArg Iso.hom (associatorNatIso_app d f' g h)
  rw [ha, hb] at hn
  dsimp only [leftIteration, rightIteration, Functor.comp_map, Functor.prod_map, Functor.id_map,
    CategoryTheory.prod.associator_map, Prod.mkHom] at hn
  have hid : (composition d b.value c.value e.value).map
      (show (g, h) ⟶ (g, h) from (𝟙 g, 𝟙 h)) = 𝟙 (g ≫ h) :=
    (composition d b.value c.value e.value).map_id (g, h)
  rw [hid] at hn
  exact hn

/-- The middle-variable slice proves associativity of the two native whiskerings. -/
theorem whisker_assoc {a b c e : Obj d} (f : a ⟶ b) {g g' : b ⟶ c}
    (η : g ⟶ g') (h : c ⟶ e) :
    whiskerRight d (whiskerLeft d f η) h =
      (associator d f g h).hom ≫ whiskerLeft d f (whiskerRight d η h) ≫
        (associator d f g' h).inv := by
  have hn := (NatIso.naturality_2 (associatorNatIso d a b c e)
    (show ((f, g), h) ⟶ ((f, g'), h) from ((𝟙 f, η), 𝟙 h))).symm
  have ha : (associatorNatIso d a b c e).hom.app ((f, g), h) = (associator d f g h).hom :=
    congrArg Iso.hom (associatorNatIso_app d f g h)
  have hb : (associatorNatIso d a b c e).inv.app ((f, g'), h) = (associator d f g' h).inv :=
    congrArg Iso.inv (associatorNatIso_app d f g' h)
  rw [ha, hb] at hn
  dsimp only [leftIteration, rightIteration, Functor.comp_map, Functor.prod_map, Functor.id_map,
    CategoryTheory.prod.associator_map, Prod.mkHom] at hn
  exact hn

private theorem associator_square {a b c e : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (leftChart d f g h).inv ≫ (forward d a e).map (associator d f g h).hom =
      (α_ ((forward d a b).obj f) ((forward d b c).obj g) ((forward d c e).obj h)).hom ≫
        (rightChart d f g h).inv := by
  rw [forward_associator]
  simp only [Iso.inv_hom_id_assoc]

/-- Extend an original-to-native image chart using the actual outer binary counit. -/
def liftRight {a b c : Obj d} {x : a.value ⟶ b.value} {f : a ⟶ b}
    (j : x ≅ (forward d a b).obj f) (g : b ⟶ c) :
    x ≫ (forward d b c).obj g ≅ (forward d a c).obj (f ≫ g) :=
  whiskerRightIso j ((forward d b c).obj g) ≪≫ (binary d f g).symm

/-- Extend the other image chart while preserving its independent binary counit. -/
def liftLeft {a b c : Obj d} (f : a ⟶ b) {y : b.value ⟶ c.value} {g : b ⟶ c}
    (j : y ≅ (forward d b c).obj g) :
    (forward d a b).obj f ≫ y ≅ (forward d a c).obj (f ≫ g) :=
  whiskerLeftIso ((forward d a b).obj f) j ≪≫ (binary d f g).symm

private theorem liftRight_square {a b c : Obj d}
    {x y : a.value ⟶ b.value} {f f' : a ⟶ b}
    (j : x ≅ (forward d a b).obj f) (k : y ≅ (forward d a b).obj f')
    (η : x ⟶ y) (θ : f ⟶ f')
    (hh : j.hom ≫ (forward d a b).map θ = η ≫ k.hom) (g : b ⟶ c) :
    (liftRight d j g).hom ≫ (forward d a c).map (whiskerRight d θ g) =
      η ▷ (forward d b c).obj g ≫ (liftRight d k g).hom := by
  simp only [liftRight, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    forward_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.comp_whiskerRight_assoc, hh, Bicategory.comp_whiskerRight_assoc]

private theorem liftLeft_square {a b c : Obj d} (f : a ⟶ b)
    {y z : b.value ⟶ c.value} {g g' : b ⟶ c}
    (j : y ≅ (forward d b c).obj g) (k : z ≅ (forward d b c).obj g')
    (η : y ⟶ z) (θ : g ⟶ g')
    (hh : j.hom ≫ (forward d b c).map θ = η ≫ k.hom) :
    (liftLeft d f j).hom ≫ (forward d a c).map (whiskerLeft d f θ) =
      (forward d a b).obj f ◁ η ≫ (liftLeft d f k).hom := by
  simp only [liftLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    forward_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, hh, Bicategory.whiskerLeft_comp_assoc]

/-- The complete left-associated four-input image chart. -/
def fourLeft {a b c e t : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (((forward d a b).obj f ≫ (forward d b c).obj g) ≫ (forward d c e).obj h) ≫
        (forward d e t).obj i ≅ (forward d a t).obj (((f ≫ g) ≫ h) ≫ i) :=
  liftRight d (leftChart d f g h).symm i

/-- The first intermediate chart uses the actual inner right-association image. -/
def fourLeftInner {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    ((forward d a b).obj f ≫ ((forward d b c).obj g ≫ (forward d c e).obj h)) ≫
        (forward d e t).obj i ≅ (forward d a t).obj ((f ≫ (g ≫ h)) ≫ i) :=
  liftRight d (rightChart d f g h).symm i

/-- The second intermediate chart keeps the other actual nested native composition. -/
def fourRightInner {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (forward d a b).obj f ≫ (((forward d b c).obj g ≫ (forward d c e).obj h) ≫
        (forward d e t).obj i) ≅ (forward d a t).obj (f ≫ ((g ≫ h) ≫ i)) :=
  liftLeft d f (leftChart d g h i).symm

/-- The fully right-associated four-input image chart. -/
def fourRight {a b c e t : Obj d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (forward d a b).obj f ≫ ((forward d b c).obj g ≫ ((forward d c e).obj h ≫
        (forward d e t).obj i)) ≅ (forward d a t).obj (f ≫ (g ≫ (h ≫ i))) :=
  liftLeft d f (rightChart d g h i).symm

/-- The balanced chart uses the independent first and last binary counits. -/
def fourBalanced {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    ((forward d a b).obj f ≫ (forward d b c).obj g) ≫
        ((forward d c e).obj h ≫ (forward d e t).obj i) ≅
      (forward d a t).obj ((f ≫ g) ≫ (h ≫ i)) :=
  whiskerRightIso (binary d f g).symm
      ((forward d c e).obj h ≫ (forward d e t).obj i) ≪≫
    liftLeft d (f ≫ g) (binary d h i).symm

private theorem fourLeftInner_middle {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    fourLeftInner d f g h i =
      whiskerRightIso (whiskerLeftIso ((forward d a b).obj f) (binary d g h).symm)
          ((forward d e t).obj i) ≪≫ (leftChart d f (g ≫ h) i).symm := by
  apply Iso.ext
  simp only [fourLeftInner, liftRight, leftChart, rightChart, leftInside, rightInside,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Bicategory.comp_whiskerRight, Category.assoc]

private theorem fourRightInner_middle {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    fourRightInner d f g h i =
      whiskerLeftIso ((forward d a b).obj f)
          (whiskerRightIso (binary d g h).symm ((forward d e t).obj i)) ≪≫
        (rightChart d f (g ≫ h) i).symm := by
  apply Iso.ext
  simp only [fourRightInner, liftLeft, leftChart, rightChart, leftInside, rightInside,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Bicategory.whiskerLeft_comp, Category.assoc]

private theorem fourLeft_first {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    fourLeft d f g h i =
      whiskerRightIso (whiskerRightIso (binary d f g).symm ((forward d c e).obj h))
          ((forward d e t).obj i) ≪≫ (leftChart d (f ≫ g) h i).symm := by
  apply Iso.ext
  simp only [fourLeft, liftRight, leftChart, leftInside, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, whiskerRightIso_hom, whiskerRightIso_inv,
    Bicategory.comp_whiskerRight, Category.assoc]

private theorem fourBalanced_last {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    fourBalanced d f g h i =
      whiskerLeftIso ((forward d a b).obj f ≫ (forward d b c).obj g)
          (binary d h i).symm ≪≫ (leftChart d f g (h ≫ i)).symm := by
  apply Iso.ext
  simp only [fourBalanced, liftLeft, leftChart, leftInside, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom]
  rw [Bicategory.whisker_exchange_assoc]

private theorem fourRight_last {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    fourRight d f g h i =
      whiskerLeftIso ((forward d a b).obj f)
          (whiskerLeftIso ((forward d b c).obj g) (binary d h i).symm) ≪≫
        (rightChart d f g (h ≫ i)).symm := by
  apply Iso.ext
  simp only [fourRight, liftLeft, rightChart, rightInside, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Bicategory.whiskerLeft_comp, Category.assoc]

@[reassoc]
private theorem four_first {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (fourLeft d f g h i).hom ≫
        (forward d a t).map (whiskerRight d (associator d f g h).hom i) =
      (α_ ((forward d a b).obj f) ((forward d b c).obj g) ((forward d c e).obj h)).hom ▷
        (forward d e t).obj i ≫ (fourLeftInner d f g h i).hom :=
  liftRight_square d _ _ _ _ (associator_square d f g h) i

@[reassoc]
private theorem four_middle {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (fourLeftInner d f g h i).hom ≫ (forward d a t).map (associator d f (g ≫ h) i).hom =
      (α_ ((forward d a b).obj f) ((forward d b c).obj g ≫ (forward d c e).obj h)
        ((forward d e t).obj i)).hom ≫ (fourRightInner d f g h i).hom := by
  rw [fourLeftInner_middle, fourRightInner_middle]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [associator_square, Bicategory.associator_naturality_middle_assoc]

@[reassoc]
private theorem four_last {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (fourRightInner d f g h i).hom ≫
        (forward d a t).map (whiskerLeft d f (associator d g h i).hom) =
      (forward d a b).obj f ◁
        (α_ ((forward d b c).obj g) ((forward d c e).obj h) ((forward d e t).obj i)).hom ≫
          (fourRight d f g h i).hom :=
  liftLeft_square d f _ _ _ _ (associator_square d g h i)

@[reassoc]
private theorem four_upper {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (fourLeft d f g h i).hom ≫ (forward d a t).map (associator d (f ≫ g) h i).hom =
      (α_ ((forward d a b).obj f ≫ (forward d b c).obj g) ((forward d c e).obj h)
        ((forward d e t).obj i)).hom ≫ (fourBalanced d f g h i).hom := by
  rw [fourLeft_first]
  simp only [fourBalanced, liftLeft, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [associator_square, Bicategory.associator_naturality_left_assoc]
  simp only [rightChart, rightInside, Iso.trans_inv, whiskerLeftIso_inv]

@[reassoc]
private theorem four_lower {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (fourBalanced d f g h i).hom ≫ (forward d a t).map (associator d f g (h ≫ i)).hom =
      (α_ ((forward d a b).obj f) ((forward d b c).obj g)
        ((forward d c e).obj h ≫ (forward d e t).obj i)).hom ≫ (fourRight d f g h i).hom := by
  rw [fourBalanced_last, fourRight_last]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [associator_square, Bicategory.associator_naturality_right_assoc]

/-- Faithful reflection of the five actual image squares proves the native pentagon. -/
theorem pentagon {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    whiskerRight d (associator d f g h).hom i ≫
        (associator d f (g ≫ h) i).hom ≫ whiskerLeft d f (associator d g h i).hom =
      (associator d (f ≫ g) h i).hom ≫ (associator d f g (h ≫ i)).hom := by
  apply (d.equivalence a.value t.value).functor.map_injective
  change (forward d a t).map
      (whiskerRight d (associator d f g h).hom i ≫
        (associator d f (g ≫ h) i).hom ≫ whiskerLeft d f (associator d g h i).hom) =
    (forward d a t).map ((associator d (f ≫ g) h i).hom ≫ (associator d f g (h ≫ i)).hom)
  simp only [CategoryTheory.Functor.map_comp]
  apply (cancel_epi (fourLeft d f g h i).hom).mp
  rw [four_first_assoc, four_middle_assoc, four_last, four_upper_assoc, four_lower]
  simpa only [Category.assoc] using congrArg (fun η => η ≫ (fourRight d f g h i).hom)
    (Bicategory.pentagon ((forward d a b).obj f) ((forward d b c).obj g)
      ((forward d c e).obj h) ((forward d e t).obj i))

/-- The native triangle retains the actual counit identifying its chosen identity. -/
theorem triangle {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (associator d f (𝟙 b) g).hom ≫ whiskerLeft d f (leftUnitor d g).hom =
      whiskerRight d (rightUnitor d f).hom g := by
  apply (d.equivalence a.value c.value).functor.map_injective
  change (forward d a c).map
      ((associator d f (𝟙 b) g).hom ≫ whiskerLeft d f (leftUnitor d g).hom) =
    (forward d a c).map (whiskerRight d (rightUnitor d f).hom g)
  rw [CategoryTheory.Functor.map_comp, forward_associator,
    forward_whiskerLeft, forward_whiskerRight, forward_leftUnitor, forward_rightUnitor]
  simp only [leftChart, rightChart, leftInside, rightInside,
    Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_inv,
    whiskerRightIso_hom, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
    Category.id_comp, ← Bicategory.associator_naturality_middle_assoc, Bicategory.triangle_assoc]

/-- All twelve laws equip the full specified Hom categories with a genuine bicategory. -/
instance bicategory : Bicategory.{wH, vH} (Obj d) where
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

end CategoryTheory.Bicategory.HomCategoryTransport
