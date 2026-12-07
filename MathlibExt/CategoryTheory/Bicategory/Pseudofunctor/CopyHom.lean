/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.NatIso
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
/-!
# Replacement of the hom objects of a pseudofunctor

Given a pseudofunctor `F` and chosen isomorphisms `m f ≅ F.map f`, replace its
one-cell values by `m f`. The two-cell action is conjugation by the chosen
isomorphisms. The identity and composition isomorphisms, both whiskering laws,
and all three associativity and unit laws are transported from `F`.

This construction is used to give the string evaluation and singleton hom
pseudofunctors their specified, literal one-cell values.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Pseudofunctor
open Bicategory
universe wCopyA vCopyA uCopyA wCopyB vCopyB uCopyB

private theorem copy_iso_whisker_left
    {C : Type*} [Bicategory C] {A B D : C}
    {Ff cf : A ⟶ B} {Fg cg Fh ch : B ⟶ D}
    (sf : Ff ≅ cf) (sg : Fg ≅ cg) (sh : Fh ≅ ch) (η : cg ⟶ ch) :
    ((Bicategory.whiskerRightIso sf.symm cg ≪≫
          Bicategory.whiskerLeftIso Ff sg.symm).hom ≫
        (Ff ◁ (sg.hom ≫ η ≫ sh.inv)) ≫
        (Bicategory.whiskerRightIso sf.symm ch ≪≫
          Bicategory.whiskerLeftIso Ff sh.symm).inv) =
      cf ◁ η := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Category.assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Bicategory.whisker_exchange sf.hom η]
  simp

private theorem copy_iso_whisker_right
    {C : Type*} [Bicategory C] {A B D : C}
    {Ff cf Fg cg : A ⟶ B} {Fh ch : B ⟶ D}
    (sf : Ff ≅ cf) (sg : Fg ≅ cg) (sh : Fh ≅ ch) (η : cf ⟶ cg) :
    ((Bicategory.whiskerRightIso sf.symm ch ≪≫
          Bicategory.whiskerLeftIso Ff sh.symm).hom ≫
        ((sf.hom ≫ η ≫ sg.inv) ▷ Fh) ≫
        (Bicategory.whiskerRightIso sg.symm ch ≪≫
          Bicategory.whiskerLeftIso Fg sh.symm).inv) =
      η ▷ ch := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Category.assoc]
  simp only [Bicategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [Bicategory.whisker_exchange_assoc sf.hom sh.inv]
  rw [Bicategory.whisker_exchange_assoc η sh.inv]
  rw [← Bicategory.whisker_exchange_assoc sg.inv sh.hom]
  simp

private theorem copy_iso_associator
    {C : Type*} [Bicategory C] {A B D E : C}
    {Ff cf : A ⟶ B} {Fg cg : B ⟶ D} {Fh ch : D ⟶ E}
    (sf : Ff ≅ cf) (sg : Fg ≅ cg) (sh : Fh ≅ ch) :
    let Hfg := Bicategory.whiskerRightIso sf.symm cg ≪≫
      Bicategory.whiskerLeftIso Ff sg.symm
    let Hgh := Bicategory.whiskerRightIso sg.symm ch ≪≫
      Bicategory.whiskerLeftIso Fg sh.symm
    let Uleft := Bicategory.whiskerRightIso Hfg ch ≪≫
      Bicategory.whiskerLeftIso (Ff ≫ Fg) sh.symm
    let Uright := Bicategory.whiskerRightIso sf.symm (cg ≫ ch) ≪≫
      Bicategory.whiskerLeftIso Ff Hgh
    Uleft.hom ≫ (α_ Ff Fg Fh).hom ≫ Uright.inv = (α_ cf cg ch).hom := by
  dsimp only
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Category.assoc]
  simp

private theorem copy_iso_left_unitor
    {C : Type*} [Bicategory C] {A B : C}
    {FI cI : A ⟶ A} {Ff cf : A ⟶ B}
    (sI : FI ≅ cI) (sf : Ff ≅ cf) (kI : cI ≅ 𝟙 A) :
    (Bicategory.whiskerRightIso sI.symm cf ≪≫
        Bicategory.whiskerLeftIso FI sf.symm).hom ≫
        ((sI.hom ≫ kI.hom) ▷ Ff) ≫ (λ_ Ff).hom =
      (kI.hom ▷ cf) ≫ (λ_ cf).hom ≫ sf.inv := by
  simp only [Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.comp_whiskerRight, Category.assoc]
  rw [Bicategory.whisker_exchange_assoc sI.hom sf.inv]
  simp only [← Bicategory.comp_whiskerRight_assoc]
  rw [Bicategory.whisker_exchange_assoc kI.hom sf.inv]
  rw [Bicategory.leftUnitor_naturality]
  simp only [Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp]

private theorem copy_iso_right_unitor
    {C : Type*} [Bicategory C] {A B : C}
    {Ff cf : A ⟶ B} {FI cI : B ⟶ B}
    (sf : Ff ≅ cf) (sI : FI ≅ cI) (kI : cI ≅ 𝟙 B) :
    (Bicategory.whiskerRightIso sf.symm cI ≪≫
        Bicategory.whiskerLeftIso Ff sI.symm).hom ≫
        (Ff ◁ (sI.hom ≫ kI.hom)) ≫ (ρ_ Ff).hom =
      (cf ◁ kI.hom) ≫ (ρ_ cf).hom ≫ sf.inv := by
  simp only [Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeft_comp, Category.assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whisker_exchange_assoc sf.inv kI.hom]
  rw [Bicategory.rightUnitor_naturality]

private theorem copy_iso_composite_associator
    {C : Type*} [Bicategory C] {A B D E : C}
    {Ff cf : A ⟶ B} {Fg cg : B ⟶ D} {Fh ch : D ⟶ E}
    (sf : Ff ≅ cf) (sg : Fg ≅ cg) (sh : Fh ≅ ch)
    {Ffg cfg : A ⟶ D} (sfg : Ffg ≅ cfg) {Fgh cgh : B ⟶ E} (sgh : Fgh ≅ cgh)
    (Kfg : cfg ≅ cf ≫ cg) (Kgh : cgh ≅ cg ≫ ch) :
    let Hfg := Bicategory.whiskerRightIso sf.symm cg ≪≫
      Bicategory.whiskerLeftIso Ff sg.symm
    let Hgh := Bicategory.whiskerRightIso sg.symm ch ≪≫
      Bicategory.whiskerLeftIso Fg sh.symm
    let Hfg_h := Bicategory.whiskerRightIso sfg.symm ch ≪≫
      Bicategory.whiskerLeftIso Ffg sh.symm
    let Hf_gh := Bicategory.whiskerRightIso sf.symm cgh ≪≫
      Bicategory.whiskerLeftIso Ff sgh.symm
    Hfg_h.hom ≫ ((sfg.hom ≫ Kfg.hom ≫ Hfg.hom) ▷ Fh) ≫
        (α_ Ff Fg Fh).hom ≫
        (Ff ◁ (Hgh.inv ≫ Kgh.inv ≫ sgh.inv)) ≫ Hf_gh.inv =
      (Kfg.hom ▷ ch) ≫ (α_ cf cg ch).hom ≫ (cf ◁ Kgh.inv) := by
  dsimp only
  let Hfg := Bicategory.whiskerRightIso sf.symm cg ≪≫
    Bicategory.whiskerLeftIso Ff sg.symm
  let Hgh := Bicategory.whiskerRightIso sg.symm ch ≪≫
    Bicategory.whiskerLeftIso Fg sh.symm
  let Hfg_h := Bicategory.whiskerRightIso sfg.symm ch ≪≫
    Bicategory.whiskerLeftIso Ffg sh.symm
  let Hf_gh := Bicategory.whiskerRightIso sf.symm cgh ≪≫
    Bicategory.whiskerLeftIso Ff sgh.symm
  let Uleft := Bicategory.whiskerRightIso Hfg ch ≪≫
    Bicategory.whiskerLeftIso (Ff ≫ Fg) sh.symm
  let Uright := Bicategory.whiskerRightIso sf.symm (cg ≫ ch) ≪≫
    Bicategory.whiskerLeftIso Ff Hgh
  have hleft : Hfg_h.hom ≫ ((sfg.hom ≫ Kfg.hom ≫ Hfg.hom) ▷ Fh) ≫ Uleft.inv =
      Kfg.hom ▷ ch :=
    copy_iso_whisker_right sfg Hfg.symm sh Kfg.hom
  have hmiddle : Uleft.hom ≫ (α_ Ff Fg Fh).hom ≫ Uright.inv =
      (α_ cf cg ch).hom :=
    copy_iso_associator sf sg sh
  have hright : Uright.hom ≫
      (Ff ◁ (Hgh.inv ≫ Kgh.inv ≫ sgh.inv)) ≫ Hf_gh.inv = cf ◁ Kgh.inv :=
    copy_iso_whisker_left sf Hgh.symm sgh Kgh.inv
  change Hfg_h.hom ≫ ((sfg.hom ≫ Kfg.hom ≫ Hfg.hom) ▷ Fh) ≫
      (α_ Ff Fg Fh).hom ≫
      (Ff ◁ (Hgh.inv ≫ Kgh.inv ≫ sgh.inv)) ≫ Hf_gh.inv = _
  calc
    _ = (Hfg_h.hom ≫ ((sfg.hom ≫ Kfg.hom ≫ Hfg.hom) ▷ Fh) ≫ Uleft.inv) ≫
        (Uleft.hom ≫ (α_ Ff Fg Fh).hom ≫ Uright.inv) ≫
        (Uright.hom ≫ (Ff ◁ (Hgh.inv ≫ Kgh.inv ≫ sgh.inv)) ≫ Hf_gh.inv) := by
      simp [Category.assoc]
    _ = (Kfg.hom ▷ ch) ≫ (α_ cf cg ch).hom ≫ (cf ◁ Kgh.inv) := by
      rw [hleft, hmiddle, hright]

section HomObjectCopy
variable {A : Type uCopyA} [Bicategory.{wCopyA, vCopyA} A]
  {B : Type uCopyB} [Bicategory.{wCopyB, vCopyB} B]
  (F : A ⥤ᵖ B)
  (m : ∀ {a b : A}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
  (φ : ∀ {a b : A} (f : a ⟶ b), m f ≅ F.map f)

/-- The prelax functor assembled from the genuinely copied hom functors. -/
noncomputable def copyHomPrelax : PrelaxFunctor A B :=
  PrelaxFunctor.mkOfHomFunctors F.obj
    (fun a b => (F.mapFunctor a b).copyObj (fun f => m f) (fun f => (φ f).symm))

private theorem copyHomPrelax_map {a b : A} (f : a ⟶ b) :
    (copyHomPrelax F m φ).map f = m f := rfl

private theorem copyHomPrelax_map₂ {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (copyHomPrelax F m φ).map₂ η = (φ f).hom ≫ F.map₂ η ≫ (φ g).inv := rfl

/-- The chosen comparison of the two original one-cell images with their copies. -/
def copyHomPair {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    F.map f ≫ F.map g ≅ m f ≫ m g :=
  whiskerRightIso (φ f).symm (F.map g) ≪≫ whiskerLeftIso (m f) (φ g).symm

/-- The copied identity comparison, retaining the original pseudofunctor unit cap. -/
def copyHomId (a : A) : m (𝟙 a) ≅ 𝟙 (F.obj a) :=
  φ (𝟙 a) ≪≫ F.mapId a

/-- The copied composition comparison, retaining the original compositor. -/
def copyHomComp {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    m (f ≫ g) ≅ m f ≫ m g :=
  φ (f ≫ g) ≪≫ F.mapComp f g ≪≫ copyHomPair F m φ f g

private theorem copyHom_whisker_left {a b c : A} (f : a ⟶ b)
    {g h : b ⟶ c} (η : g ⟶ h) :
    (copyHomPrelax F m φ).map₂ (f ◁ η) =
      (copyHomComp F m φ f g).hom ≫
        m f ◁ (copyHomPrelax F m φ).map₂ η ≫
          (copyHomComp F m φ f h).inv := by
  have hMiddle :
      (copyHomPair F m φ f g).hom ≫
          (m f ◁ ((φ g).hom ≫ F.map₂ η ≫ (φ h).inv)) ≫
          (copyHomPair F m φ f h).inv =
        F.map f ◁ F.map₂ η :=
    copy_iso_whisker_left (φ f) (φ g) (φ h) (F.map₂ η)
  rw [copyHomPrelax_map₂, F.map₂_whisker_left]
  calc
    _ = (φ (f ≫ g)).hom ≫ (F.mapComp f g).hom ≫
        (F.map f ◁ F.map₂ η) ≫ (F.mapComp f h).inv ≫
          (φ (f ≫ h)).inv := by simp only [Category.assoc]
    _ = (φ (f ≫ g)).hom ≫ (F.mapComp f g).hom ≫
        ((copyHomPair F m φ f g).hom ≫
          (m f ◁ ((φ g).hom ≫ F.map₂ η ≫ (φ h).inv)) ≫
          (copyHomPair F m φ f h).inv) ≫
        (F.mapComp f h).inv ≫ (φ (f ≫ h)).inv := by rw [hMiddle]
    _ = _ := by
      simp only [copyHomComp, copyHomPrelax_map₂, Iso.trans_hom,
        Iso.trans_inv, Category.assoc]
      rfl

private theorem copyHom_whisker_right {a b c : A} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b ⟶ c) :
    (copyHomPrelax F m φ).map₂ (η ▷ h) =
      (copyHomComp F m φ f h).hom ≫
        (copyHomPrelax F m φ).map₂ η ▷ m h ≫
          (copyHomComp F m φ g h).inv := by
  have hMiddle :
      (copyHomPair F m φ f h).hom ≫
          (((φ f).hom ≫ F.map₂ η ≫ (φ g).inv) ▷ m h) ≫
          (copyHomPair F m φ g h).inv =
        F.map₂ η ▷ F.map h :=
    copy_iso_whisker_right (φ f) (φ g) (φ h) (F.map₂ η)
  rw [copyHomPrelax_map₂, F.map₂_whisker_right]
  calc
    _ = (φ (f ≫ h)).hom ≫ (F.mapComp f h).hom ≫
        (F.map₂ η ▷ F.map h) ≫ (F.mapComp g h).inv ≫
          (φ (g ≫ h)).inv := by simp only [Category.assoc]
    _ = (φ (f ≫ h)).hom ≫ (F.mapComp f h).hom ≫
        ((copyHomPair F m φ f h).hom ≫
          (((φ f).hom ≫ F.map₂ η ≫ (φ g).inv) ▷ m h) ≫
          (copyHomPair F m φ g h).inv) ≫
        (F.mapComp g h).inv ≫ (φ (g ≫ h)).inv := by rw [hMiddle]
    _ = _ := by
      simp only [copyHomComp, copyHomPrelax_map₂, Iso.trans_hom,
        Iso.trans_inv, Category.assoc]
      rfl

private theorem copyHom_associator {a b c d : A}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (copyHomPrelax F m φ).map₂ (α_ f g h).hom =
      (copyHomComp F m φ (f ≫ g) h).hom ≫
        (copyHomComp F m φ f g).hom ▷ m h ≫
        (α_ (m f) (m g) (m h)).hom ≫
        m f ◁ (copyHomComp F m φ g h).inv ≫
        (copyHomComp F m φ f (g ≫ h)).inv := by
  have hMiddle :
      (copyHomPair F m φ (f ≫ g) h).hom ≫
        (((φ (f ≫ g)).hom ≫ (F.mapComp f g).hom ≫
          (copyHomPair F m φ f g).hom) ▷ m h) ≫
        (α_ (m f) (m g) (m h)).hom ≫
        m f ◁ ((copyHomPair F m φ g h).inv ≫
          (F.mapComp g h).inv ≫ (φ (g ≫ h)).inv) ≫
        (copyHomPair F m φ f (g ≫ h)).inv =
      (F.mapComp f g).hom ▷ F.map h ≫
        (α_ (F.map f) (F.map g) (F.map h)).hom ≫
        F.map f ◁ (F.mapComp g h).inv :=
    copy_iso_composite_associator (φ f) (φ g) (φ h)
      (φ (f ≫ g)) (φ (g ≫ h)) (F.mapComp f g) (F.mapComp g h)
  rw [copyHomPrelax_map₂, F.map₂_associator]
  calc
    _ = (φ ((f ≫ g) ≫ h)).hom ≫ (F.mapComp (f ≫ g) h).hom ≫
        ((F.mapComp f g).hom ▷ F.map h ≫
          (α_ (F.map f) (F.map g) (F.map h)).hom ≫
          F.map f ◁ (F.mapComp g h).inv) ≫
        (F.mapComp f (g ≫ h)).inv ≫ (φ (f ≫ (g ≫ h))).inv := by
      simp only [Category.assoc]
    _ = (φ ((f ≫ g) ≫ h)).hom ≫ (F.mapComp (f ≫ g) h).hom ≫
        ((copyHomPair F m φ (f ≫ g) h).hom ≫
          (((φ (f ≫ g)).hom ≫ (F.mapComp f g).hom ≫
            (copyHomPair F m φ f g).hom) ▷ m h) ≫
          (α_ (m f) (m g) (m h)).hom ≫
          m f ◁ ((copyHomPair F m φ g h).inv ≫
            (F.mapComp g h).inv ≫ (φ (g ≫ h)).inv) ≫
          (copyHomPair F m φ f (g ≫ h)).inv) ≫
        (F.mapComp f (g ≫ h)).inv ≫ (φ (f ≫ (g ≫ h))).inv := by
      rw [hMiddle]
    _ = _ := by
      simp only [copyHomComp, Iso.trans_hom, Iso.trans_inv,
        Category.assoc]

private theorem copyHom_left_unitor {a b : A} (f : a ⟶ b) :
    (copyHomPrelax F m φ).map₂ (λ_ f).hom =
      (copyHomComp F m φ (𝟙 a) f).hom ≫
        (copyHomId F m φ a).hom ▷ m f ≫ (λ_ (m f)).hom := by
  have hMiddle :
      (copyHomPair F m φ (𝟙 a) f).hom ≫
        (((φ (𝟙 a)).hom ≫ (F.mapId a).hom) ▷ m f) ≫
        (λ_ (m f)).hom =
      (F.mapId a).hom ▷ F.map f ≫ (λ_ (F.map f)).hom ≫ (φ f).inv :=
    copy_iso_left_unitor (φ (𝟙 a)) (φ f) (F.mapId a)
  rw [copyHomPrelax_map₂, F.map₂_left_unitor]
  calc
    _ = (φ ((𝟙 a) ≫ f)).hom ≫ (F.mapComp (𝟙 a) f).hom ≫
        ((F.mapId a).hom ▷ F.map f ≫ (λ_ (F.map f)).hom ≫
          (φ f).inv) := by simp only [Category.assoc]
    _ = (φ ((𝟙 a) ≫ f)).hom ≫ (F.mapComp (𝟙 a) f).hom ≫
        ((copyHomPair F m φ (𝟙 a) f).hom ≫
          (((φ (𝟙 a)).hom ≫ (F.mapId a).hom) ▷ m f) ≫
          (λ_ (m f)).hom) := by rw [hMiddle]
    _ = _ := by
      simp only [copyHomComp, copyHomId, Iso.trans_hom, Category.assoc]

private theorem copyHom_right_unitor {a b : A} (f : a ⟶ b) :
    (copyHomPrelax F m φ).map₂ (ρ_ f).hom =
      (copyHomComp F m φ f (𝟙 b)).hom ≫
        m f ◁ (copyHomId F m φ b).hom ≫ (ρ_ (m f)).hom := by
  have hMiddle :
      (copyHomPair F m φ f (𝟙 b)).hom ≫
        (m f ◁ ((φ (𝟙 b)).hom ≫ (F.mapId b).hom)) ≫
        (ρ_ (m f)).hom =
      F.map f ◁ (F.mapId b).hom ≫ (ρ_ (F.map f)).hom ≫ (φ f).inv :=
    copy_iso_right_unitor (φ f) (φ (𝟙 b)) (F.mapId b)
  rw [copyHomPrelax_map₂, F.map₂_right_unitor]
  calc
    _ = (φ (f ≫ (𝟙 b))).hom ≫ (F.mapComp f (𝟙 b)).hom ≫
        (F.map f ◁ (F.mapId b).hom ≫ (ρ_ (F.map f)).hom ≫
          (φ f).inv) := by simp only [Category.assoc]
    _ = (φ (f ≫ (𝟙 b))).hom ≫ (F.mapComp f (𝟙 b)).hom ≫
        ((copyHomPair F m φ f (𝟙 b)).hom ≫
          (m f ◁ ((φ (𝟙 b)).hom ≫ (F.mapId b).hom)) ≫
          (ρ_ (m f)).hom) := by rw [hMiddle]
    _ = _ := by
      simp only [copyHomComp, copyHomId, Iso.trans_hom, Category.assoc]

/-- Replace the one-cell values of a pseudofunctor by specified isomorphic
values, retaining its complete weak pseudofunctor structure. -/
noncomputable def copyHom : A ⥤ᵖ B where
  toPrelaxFunctor := copyHomPrelax F m φ
  mapId := copyHomId F m φ
  mapComp := copyHomComp F m φ
  map₂_whisker_left := by
    exact copyHom_whisker_left F m φ
  map₂_whisker_right := by
    exact copyHom_whisker_right F m φ
  map₂_associator := by
    exact copyHom_associator F m φ
  map₂_left_unitor := by
    exact copyHom_left_unitor F m φ
  map₂_right_unitor := by
    exact copyHom_right_unitor F m φ

/-- The object map is unchanged by hom-object replacement. -/
@[simp] theorem copyHom_obj (a : A) : (copyHom F m φ).obj a = F.obj a := rfl

/-- The copied pseudofunctor has exactly the specified one-cell values. -/
@[simp] theorem copyHom_map {a b : A} (f : a ⟶ b) :
    (copyHom F m φ).map f = m f := rfl

/-- The two-cell action conjugates the original action by the chosen comparisons. -/
@[simp] theorem copyHom_map₂ {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (copyHom F m φ).map₂ η = (φ f).hom ≫ F.map₂ η ≫ (φ g).inv := rfl

/-- The identity comparison retains the original weak pseudofunctor unit cap. -/
@[simp] theorem copyHom_mapId (a : A) :
    (copyHom F m φ).mapId a = φ (𝟙 a) ≪≫ F.mapId a := rfl

/-- The composition comparison retains every original compositor and chosen-iso factor. -/
@[simp] theorem copyHom_mapComp {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (copyHom F m φ).mapComp f g =
      φ (f ≫ g) ≪≫ F.mapComp f g ≪≫
        (whiskerRightIso (φ f).symm (F.map g) ≪≫
          whiskerLeftIso (m f) (φ g).symm) := rfl

/-- The copied hom functor is isomorphic to the original hom functor by the
specified comparisons, rather than by an endpoint equality. -/
def copyHomMapFunctorIso (a b : A) :
    F.toPrelaxFunctor.mapFunctor a b ≅
      (copyHom F m φ).toPrelaxFunctor.mapFunctor a b :=
  (F.toPrelaxFunctor.mapFunctor a b).isoCopyObj
    (fun f => m f) (fun f => (φ f).symm)

/-- The forward hom-functor comparison is the inverse of the specified one-cell iso. -/
@[simp] theorem copyHomMapFunctorIso_hom_app (a b : A) (f : a ⟶ b) :
    (copyHomMapFunctorIso F m φ a b).hom.app f = (φ f).inv := rfl

/-- The inverse hom-functor comparison is the specified one-cell iso. -/
@[simp] theorem copyHomMapFunctorIso_inv_app (a b : A) (f : a ⟶ b) :
    (copyHomMapFunctorIso F m φ a b).inv.app f = (φ f).hom := rfl

end HomObjectCopy

section ExactHomFunctors

variable {A : Type uCopyA} [Bicategory.{wCopyA, vCopyA} A]
  {B : Type uCopyB} [Bicategory.{wCopyB, vCopyB} B]
  (F : A ⥤ᵖ B)
  (H : ∀ a b : A, (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b))
  (ι : ∀ a b : A, H a b ≅ F.toPrelaxFunctor.mapFunctor a b)

/-- Naturality of the supplied Hom comparison identifies the canonical
copied two-cell action with the complete original Hom-functor map. -/
theorem copyHom_map₂_of_homFunctorIso {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (copyHom F (fun {a b} f => (H a b).obj f)
      (fun {a b} f => (ι a b).app f)).map₂ η = (H a b).map η := by
  have cancellation :
      (((ι a b).app f).hom ≫ F.map₂ η) ≫ ((ι a b).app g).inv = (H a b).map η :=
    (Iso.comp_inv_eq ((ι a b).app g)).2 ((ι a b).hom.naturality η).symm
  exact (copyHom_map₂ F (fun {a b} f => (H a b).obj f)
    (fun {a b} f => (ι a b).app f) η).trans
      ((Category.assoc ((ι a b).app f).hom (F.map₂ η) ((ι a b).app g).inv).symm.trans
        cancellation)

/-- Reindex the existing copied weak structure onto the literal supplied
Hom functors. Only the canonical copied two-cell readback is used to
transport its five weak laws; all original unit/compositor data stay direct. -/
noncomputable def copyHomOfHomFunctors
    (F : A ⥤ᵖ B)
    (H : ∀ a b : A, (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b))
    (ι : ∀ a b : A, H a b ≅ F.toPrelaxFunctor.mapFunctor a b) : A ⥤ᵖ B := by
  let G : A ⥤ᵖ B := copyHom F (fun {a b} f => (H a b).obj f)
    (fun {a b} f => (ι a b).app f)
  exact
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors F.obj H
      mapId := G.mapId
      mapComp := G.mapComp
      map₂_whisker_left := fun {a b c} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) => by
        have law : G.map₂ (f ◁ η) = (G.mapComp f g).hom ≫
            (H a b).obj f ◁ G.map₂ η ≫ (G.mapComp f h).inv :=
          G.map₂_whisker_left f η
        exact (copyHom_map₂_of_homFunctorIso F H ι (f ◁ η)).symm.trans
          (law.trans (congrArg
            (fun θ => (G.mapComp f g).hom ≫ (H a b).obj f ◁ θ ≫ (G.mapComp f h).inv)
            (copyHom_map₂_of_homFunctorIso F H ι η)))
      map₂_whisker_right := fun {a b c} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) => by
        have law : G.map₂ (η ▷ h) = (G.mapComp f h).hom ≫
            G.map₂ η ▷ (H b c).obj h ≫ (G.mapComp g h).inv :=
          G.map₂_whisker_right η h
        exact (copyHom_map₂_of_homFunctorIso F H ι (η ▷ h)).symm.trans
          (law.trans (congrArg
            (fun θ => (G.mapComp f h).hom ≫ θ ▷ (H b c).obj h ≫ (G.mapComp g h).inv)
            (copyHom_map₂_of_homFunctorIso F H ι η)))
      map₂_associator := fun {a b c d} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) => by
        have law : G.map₂ (α_ f g h).hom =
            (G.mapComp (f ≫ g) h).hom ≫ (G.mapComp f g).hom ▷ (H c d).obj h ≫
              (α_ ((H a b).obj f) ((H b c).obj g) ((H c d).obj h)).hom ≫
              (H a b).obj f ◁ (G.mapComp g h).inv ≫ (G.mapComp f (g ≫ h)).inv :=
          G.map₂_associator f g h
        exact (copyHom_map₂_of_homFunctorIso F H ι (α_ f g h).hom).symm.trans law
      map₂_left_unitor := fun {a b} (f : a ⟶ b) => by
        have law : G.map₂ (λ_ f).hom = (G.mapComp (𝟙 a) f).hom ≫
            (G.mapId a).hom ▷ (H a b).obj f ≫ (λ_ ((H a b).obj f)).hom :=
          G.map₂_left_unitor f
        exact (copyHom_map₂_of_homFunctorIso F H ι (λ_ f).hom).symm.trans law
      map₂_right_unitor := fun {a b} (f : a ⟶ b) => by
        have law : G.map₂ (ρ_ f).hom = (G.mapComp f (𝟙 b)).hom ≫
            (H a b).obj f ◁ (G.mapId b).hom ≫ (ρ_ ((H a b).obj f)).hom :=
          G.map₂_right_unitor f
        exact (copyHom_map₂_of_homFunctorIso F H ι (ρ_ f).hom).symm.trans law }

/-- The reindexing keeps each entire supplied Hom functor literally. -/
@[simp] theorem copyHomOfHomFunctors_mapFunctor (a b : A) :
    (copyHomOfHomFunctors F H ι).toPrelaxFunctor.mapFunctor a b = H a b := rfl

/-- The reindexed identity comparison is the same canonical copied cap. -/
@[simp] theorem copyHomOfHomFunctors_mapId (a : A) :
    (copyHomOfHomFunctors F H ι).mapId a = (ι a a).app (𝟙 a) ≪≫ F.mapId a := rfl

/-- The reindexed compositor keeps the same copied comparison factors. -/
@[simp] theorem copyHomOfHomFunctors_mapComp {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (copyHomOfHomFunctors F H ι).mapComp f g =
      (ι a c).app (f ≫ g) ≪≫ F.mapComp f g ≪≫
        copyHomPair F (fun {a b} f => (H a b).obj f)
          (fun {a b} f => (ι a b).app f) f g := rfl

/-- Reindexing changes no complete copied pseudofunctor data. This whole
identity supplies canonical comparison/equivalence reuse without another
weak-functor or comparison construction. -/
theorem copyHomOfHomFunctors_eq_copyHom :
    copyHomOfHomFunctors F H ι =
      copyHom F (fun {a b} f => (H a b).obj f) (fun {a b} f => (ι a b).app f) := by
  refine Pseudofunctor.ext' ?_ (fun _ => HEq.rfl) (fun _ _ => HEq.rfl)
  refine PrelaxFunctor.ext' rfl (fun _ => HEq.rfl) (fun η => heq_of_eq ?_)
  exact (copyHom_map₂_of_homFunctorIso F H ι η).symm

end ExactHomFunctors
end CategoryTheory.Pseudofunctor
