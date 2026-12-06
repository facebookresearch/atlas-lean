/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportFunctor
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Icon

/-!
# Coherent identity-on-Hom comparisons of actual composition choices

All tagged bicategories are constructed from genuine natural binary Isos.
The comparison pseudofunctors keep original objects and two-cells. Their
composition and identity icons are derived by canceling the actual binary
comparison, rather than supplied as coherence certificates.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Bicategory.CompositionTransport
variable {B : Type u} [Bicategory.{w,v} B]

private theorem identityComponent {D : Type v} [Category.{w} D] (x : D) :
    (Iso.refl (𝟭 D)).hom.app x = 𝟙 x := rfl

/-- Change the tag and retain its individual original object. -/
def retag (d e : Data (B := B)) (a : Obj d) : Obj e := ⟨a.value⟩

/-- The actual comparison pseudofunctor factors through the original bicategory. -/
def compare (d e : Data (B := B)) : Pseudofunctor (Obj d) (Obj e) :=
  (forget d).comp (lift e)

/-- The comparison has exactly the prescribed original object function. -/
def fixedCompare (d e : Data (B := B)) : Pseudofunctor.WithObjects (retag d e) where
  functor := compare d e
  obj_eq := rfl

/-- Its compositor is the original inverse comparison followed by the new forward comparison. -/
theorem compare_mapComp (d e : Data (B := B)) {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (compare d e).mapComp f g =
      ((d.comparison a.value b.value c.value).app (f,g)).symm ≪≫
        (e.comparison a.value b.value c.value).app (f,g) := by
  apply Iso.ext
  rfl

/-- A change of actual binary choice retains every original two-cell literally. -/
theorem compare_map₂ (d e : Data (B := B)) {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) :
    (compare d e).map₂ η = η := rfl

/-- The actual two-step comparison has the same fixed original object function as the direct one. -/
def fixedComposite (d e t : Data (B := B)) : Pseudofunctor.WithObjects (retag d t) where
  functor := (compare d e).comp (compare e t)
  obj_eq := rfl

private theorem fixedCompare_homFunctor (d e : Data (B := B)) (a b : Obj d) :
    (fixedCompare d e).homFunctor a b = 𝟭 (a.value ⟶ b.value) := rfl

private theorem fixedComposite_homFunctor (d e t : Data (B := B)) (a b : Obj d) :
    (fixedComposite d e t).homFunctor a b = 𝟭 (a.value ⟶ b.value) := rfl

private theorem fixedCompare_unit (d e : Data (B := B)) (a : Obj d) :
    (fixedCompare d e).unit a = Iso.refl (𝟙 a.value) := by
  apply Iso.ext
  exact Category.id_comp _

private theorem fixedComposite_unit (d e t : Data (B := B)) (a : Obj d) :
    (fixedComposite d e t).unit a = Iso.refl (𝟙 a.value) := by
  apply Iso.ext
  change ((𝟙 (𝟙 a.value)) ≫ (𝟙 (𝟙 a.value))) ≫
      ((𝟙 (𝟙 a.value)) ≫ (𝟙 (𝟙 a.value))) = 𝟙 (𝟙 a.value)
  simp only [Category.id_comp]

private theorem fixedCompare_compositor (d e : Data (B := B)) {a b c : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) :
    (fixedCompare d e).compositor f g =
      ((d.comparison a.value b.value c.value).app (f,g)).symm ≪≫
        (e.comparison a.value b.value c.value).app (f,g) := by
  apply Iso.ext
  rfl

private theorem fixedComposite_compositor (d e t : Data (B := B)) {a b c : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) :
    (fixedComposite d e t).compositor f g =
      (((d.comparison a.value b.value c.value).app (f,g)).symm ≪≫
        (e.comparison a.value b.value c.value).app (f,g)) ≪≫
      (((e.comparison a.value b.value c.value).app (f,g)).symm ≪≫
        (t.comparison a.value b.value c.value).app (f,g)) := by
  apply Iso.ext
  rfl

/-- The actual compositors cancel their intermediate inverse choice. -/
def compositionIcon (d e t : Data (B := B)) :
    Pseudofunctor.Icon (fixedComposite d e t) (fixedCompare d t) where
  homIso a b := Iso.refl ((fixedCompare d t).homFunctor a b)
  unit a := by
    simp only [Iso.refl_hom, fixedCompare_homFunctor,
      fixedCompare_unit, fixedComposite_unit, Functor.id_obj,
      Iso.refl_hom]
    change (𝟙 (𝟙 a.value)) ≫ (𝟙 (𝟙 a.value)) = 𝟙 (𝟙 a.value)
    exact Category.id_comp _
  composition {a b c} f g := by
    simp only [fixedCompare_homFunctor,
      fixedComposite_homFunctor, fixedCompare_compositor, fixedComposite_compositor,
      Functor.id_obj,
      Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
      Iso.app_inv, Category.assoc, Iso.hom_inv_id_app_assoc]
    change (𝟙 ((d.composition a.value b.value c.value).obj (f,g))) ≫
        ((d.comparison a.value b.value c.value).inv.app (f,g) ≫
          (t.comparison a.value b.value c.value).hom.app (f,g)) =
      ((d.comparison a.value b.value c.value).inv.app (f,g) ≫
          (t.comparison a.value b.value c.value).hom.app (f,g)) ≫
        (@Obj.whiskerRight B _ t ⟨a.value⟩ ⟨b.value⟩ ⟨c.value⟩ f f (𝟙 f) g) ≫
        (@Obj.whiskerLeft B _ t ⟨a.value⟩ ⟨b.value⟩ ⟨c.value⟩ f g g (𝟙 g))
    rw [Obj.id_whiskerRight,Obj.whiskerLeft_id]
    simp only [Category.id_comp,Category.comp_id]

/-- The literal identity pseudofunctor has the same original object function as the self comparison. -/
def fixedIdentity (d : Data (B := B)) : Pseudofunctor.WithObjects (retag d d) where
  functor := Pseudofunctor.id (Obj d)
  obj_eq := rfl

private theorem fixedIdentity_homFunctor (d : Data (B := B)) (a b : Obj d) :
    (fixedIdentity d).homFunctor a b = 𝟭 (a.value ⟶ b.value) := rfl

private theorem fixedIdentity_compositor (d : Data (B := B)) {a b c : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) :
    (fixedIdentity d).compositor f g =
      Iso.refl ((d.composition a.value b.value c.value).obj (f,g)) := rfl

/-- The actual self comparison is canonically the identity on all original Hom objects. -/
def identityIcon (d : Data (B := B)) :
    Pseudofunctor.Icon (fixedCompare d d) (fixedIdentity d) where
  homIso a b := Iso.refl ((fixedIdentity d).homFunctor a b)
  unit a := by
    change (𝟙 (𝟙 a.value)) ≫ (𝟙 (𝟙 a.value)) = (𝟙 (𝟙 a.value)) ≫ (𝟙 (𝟙 a.value))
    rfl
  composition {a b c} f g := by
    simp only [Iso.refl_hom, fixedIdentity_homFunctor,
      fixedCompare_homFunctor, fixedCompare_compositor, fixedIdentity_compositor,
      Functor.id_obj,
      Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
      Iso.app_inv, Iso.inv_hom_id_app]
    change (𝟙 ((d.composition a.value b.value c.value).obj (f,g))) ≫
        (𝟙 ((d.composition a.value b.value c.value).obj (f,g))) =
      (𝟙 ((d.composition a.value b.value c.value).obj (f,g))) ≫
        (@Obj.whiskerRight B _ d a b c f f (𝟙 f) g) ≫
        (@Obj.whiskerLeft B _ d a b c f g g (𝟙 g))
    rw [Obj.id_whiskerRight,Obj.whiskerLeft_id]
    simp only [Category.id_comp]

/-- Both choices' identity one-morphisms are the same individual original one-morphism. -/
theorem compare_mapId (d e : Data (B := B)) (a : Obj d) :
    (compare d e).mapId a = Iso.refl (𝟙 a.value) := by
  apply Iso.ext
  exact Category.id_comp _

/-- The canonical two-step icon has identity components on the original one-morphisms. -/
theorem compositionIcon_hom (d e t : Data (B := B)) (a b : Obj d) (f : a ⟶ b) :
    ((compositionIcon d e t).homIso a b).hom.app f = 𝟙 f := rfl

/-- The canonical identity icon likewise has identity original Hom components. -/
theorem identityIcon_hom (d : Data (B := B)) (a b : Obj d) (f : a ⟶ b) :
    ((identityIcon d).homIso a b).hom.app f = 𝟙 f := rfl

end CategoryTheory.Bicategory.CompositionTransport
