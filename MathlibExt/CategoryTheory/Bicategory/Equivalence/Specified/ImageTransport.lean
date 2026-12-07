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

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Transport

/-!
# Image-dressed transport counit squares

Chosen image comparisons dress the canonical transport counit square. The
resulting family is natural in arbitrary two-cells and compatible with
composition, including a genuine comparison Iso from another representative.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.SpecifiedEquivalence

open Category Bicategory

universe w v u

variable {C₀ : Type u} [Bicategory.{w, v} C₀]

/-- Dress a transport counit square by chosen image comparisons at its source
and target objects. -/
def imageTransportCounitIso
    {E0 X E1 Y : C₀}
    (e0 : SpecifiedEquivalence E0 X)
    (e1 : SpecifiedEquivalence E1 Y)
    {l0 : E0 ⟶ X} {l1 : E1 ⟶ Y}
    (i0 : l0 ≅ e0.hom) (i1 : l1 ≅ e1.hom)
    (f : X ⟶ Y) :
    (transportFunctor e0 e1).obj f ≫ l1 ≅ l0 ≫ f :=
  Bicategory.whiskerLeftIso ((transportFunctor e0 e1).obj f) i1 ≪≫
    transportCounitIso e0 e1 f ≪≫
    Bicategory.whiskerRightIso i0.symm f

/-- The two image-dressed transport squares paste through the genuine
transport compositor. The outer image comparisons remain; only the middle
inverse/hom pair is cancelled. -/
theorem imageTransportCounit_comp
    {E0 X E1 Y E2 Z : C₀}
    (e0 : SpecifiedEquivalence E0 X)
    (e1 : SpecifiedEquivalence E1 Y)
    (e2 : SpecifiedEquivalence E2 Z)
    {l0 : E0 ⟶ X} {l1 : E1 ⟶ Y} {l2 : E2 ⟶ Z}
    (i0 : l0 ≅ e0.hom) (i1 : l1 ≅ e1.hom) (i2 : l2 ≅ e2.hom)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((transportMapCompIso e0 e1 e2 f g).hom ▷ l2) ≫
        Bicategory.leftAdjointSquare.vcomp
          (imageTransportCounitIso e0 e1 i0 i1 f).hom
          (imageTransportCounitIso e1 e2 i1 i2 g).hom =
      (imageTransportCounitIso e0 e2 i0 i2 (f ≫ g)).hom := by
  let Wf := (transportFunctor e0 e1).obj f
  let Wg := (transportFunctor e1 e2).obj g
  let Wfg := (transportFunctor e0 e2).obj (f ≫ g)
  let Ω := transportMapCompIso e0 e1 e2 f g
  let Jf := transportCounitIso e0 e1 f
  let Jg := transportCounitIso e1 e2 g
  let Jfg := transportCounitIso e0 e2 (f ≫ g)
  let Kf := imageTransportCounitIso e0 e1 i0 i1 f
  let Kg := imageTransportCounitIso e1 e2 i1 i2 g
  let Kfg := imageTransportCounitIso e0 e2 i0 i2 (f ≫ g)
  have hTransport :
      (Ω.hom ▷ e2.hom) ≫
          Bicategory.leftAdjointSquare.vcomp Jf.hom Jg.hom =
        Jfg.hom :=
    transportCounit_comp e0 e1 e2 f g
  have hTargetExchange :
      (Ω.hom ▷ l2) ≫ ((Wf ≫ Wg) ◁ i2.hom) =
        (Wfg ◁ i2.hom) ≫ (Ω.hom ▷ e2.hom) :=
    (Bicategory.whisker_exchange Ω.hom i2.hom).symm
  have hTargetAssoc :
      ((Wf ≫ Wg) ◁ i2.hom) ≫ (α_ Wf Wg e2.hom).hom =
        (α_ Wf Wg l2).hom ≫ (Wf ◁ (Wg ◁ i2.hom)) :=
    Bicategory.associator_naturality_right Wf Wg i2.hom
  have hTargetMove :
      (Ω.hom ▷ l2) ≫
          (α_ Wf Wg l2).hom ≫ (Wf ◁ (Wg ◁ i2.hom)) =
        (Wfg ◁ i2.hom) ≫
          (Ω.hom ▷ e2.hom) ≫ (α_ Wf Wg e2.hom).hom := by
    calc
      _ = (Ω.hom ▷ l2) ≫
          (((Wf ≫ Wg) ◁ i2.hom) ≫ (α_ Wf Wg e2.hom).hom) :=
        congrArg (fun z => (Ω.hom ▷ l2) ≫ z) hTargetAssoc.symm
      _ = ((Ω.hom ▷ l2) ≫ ((Wf ≫ Wg) ◁ i2.hom)) ≫
          (α_ Wf Wg e2.hom).hom :=
        (Category.assoc _ _ _).symm
      _ = ((Wfg ◁ i2.hom) ≫ (Ω.hom ▷ e2.hom)) ≫
          (α_ Wf Wg e2.hom).hom :=
        congrArg (fun z => z ≫ (α_ Wf Wg e2.hom).hom) hTargetExchange
      _ = _ := Category.assoc _ _ _
  have hMiddleMove :
      (Wf ◁ (i1.inv ▷ g)) ≫
          (α_ Wf l1 g).inv ≫ ((Wf ◁ i1.hom) ▷ g) =
        (α_ Wf e1.hom g).inv := by
    have hMiddleWhisker := Bicategory.whisker_assoc Wf i1.inv g
    let aHom := (α_ Wf e1.hom g).hom
    let aInv := (α_ Wf l1 g).inv
    let x := Wf ◁ (i1.inv ▷ g)
    let y := (Wf ◁ i1.hom) ▷ g
    rw [← cancel_epi aHom]
    have hGroup :
        aHom ≫ x ≫ aInv ≫ y = (aHom ≫ x ≫ aInv) ≫ y := by
      calc
        aHom ≫ (x ≫ (aInv ≫ y)) =
            aHom ≫ ((x ≫ aInv) ≫ y) :=
          congrArg (fun z => aHom ≫ z)
            (Category.assoc x aInv y).symm
        _ = (aHom ≫ (x ≫ aInv)) ≫ y :=
          (Category.assoc aHom (x ≫ aInv) y).symm
    calc
      aHom ≫ x ≫ aInv ≫ y = (aHom ≫ x ≫ aInv) ≫ y :=
        hGroup
      _ = ((Wf ◁ i1.inv) ▷ g) ≫ y :=
        congrArg (fun z => z ≫ y) hMiddleWhisker.symm
      _ = (((Wf ◁ i1.inv) ≫ (Wf ◁ i1.hom)) ▷ g) :=
        (Bicategory.comp_whiskerRight
          (Wf ◁ i1.inv) (Wf ◁ i1.hom) g).symm
      _ = (Wf ◁ (i1.inv ≫ i1.hom)) ▷ g :=
        congrArg (fun z => z ▷ g)
          (Bicategory.whiskerLeft_comp Wf i1.inv i1.hom).symm
      _ = (Wf ◁ 𝟙 e1.hom) ▷ g :=
        congrArg (fun z => (Wf ◁ z) ▷ g) i1.inv_hom_id
      _ = (𝟙 (Wf ≫ e1.hom)) ▷ g :=
        congrArg (fun z => z ▷ g)
          (Bicategory.whiskerLeft_id Wf e1.hom)
      _ = 𝟙 ((Wf ≫ e1.hom) ≫ g) :=
        Bicategory.id_whiskerRight (Wf ≫ e1.hom) g
      _ = aHom ≫ (α_ Wf e1.hom g).inv :=
        (α_ Wf e1.hom g).hom_inv_id.symm
  have hSourceMove :
      ((i0.inv ▷ f) ▷ g) ≫ (α_ l0 f g).hom =
        (α_ e0.hom f g).hom ≫ (i0.inv ▷ (f ≫ g)) :=
    Bicategory.associator_naturality_left i0.inv f g
  let outerTarget := Wfg ◁ i2.hom
  let transportCore :=
    (Ω.hom ▷ e2.hom) ≫
      Bicategory.leftAdjointSquare.vcomp Jf.hom Jg.hom
  let outerSource := i0.inv ▷ (f ≫ g)
  let dressed := outerTarget ≫ transportCore ≫ outerSource
  let dressedAfter := outerTarget ≫ Jfg.hom ≫ outerSource
  let Cf := Wf ◁ i1.hom
  let Ef := i0.inv ▷ f
  let Cg := Wg ◁ i2.hom
  let Eg := i1.inv ▷ g
  have hKf : Kf.hom = Cf ≫ Jf.hom ≫ Ef := by
    rfl
  have hKg : Kg.hom = Cg ≫ Jg.hom ≫ Eg := by
    rfl
  have hWKg :
      Wf ◁ Kg.hom =
        (Wf ◁ Cg) ≫ (Wf ◁ Jg.hom) ≫ (Wf ◁ Eg) := by
    rw [hKg]
    simp only [Bicategory.whiskerLeft_comp]
  have hKfG :
      Kf.hom ▷ g =
        (Cf ▷ g) ≫ (Jf.hom ▷ g) ≫ (Ef ▷ g) := by
    rw [hKf]
    simp only [Bicategory.comp_whiskerRight]
  let t0 := Ω.hom ▷ l2
  let a0l := (α_ Wf Wg l2).hom
  let a0e := (α_ Wf Wg e2.hom).hom
  let amidl := (α_ Wf l1 g).inv
  let amide := (α_ Wf e1.hom g).inv
  let a2l := (α_ l0 f g).hom
  let a2e := (α_ e0.hom f g).hom
  let wtCg := Wf ◁ Cg
  let wJg := Wf ◁ Jg.hom
  let wEg := Wf ◁ Eg
  let cfG := Cf ▷ g
  let jfG := Jf.hom ▷ g
  let efG := Ef ▷ g
  let raw0 :=
    t0 ≫ a0l ≫ wtCg ≫ wJg ≫ wEg ≫ amidl ≫
      cfG ≫ jfG ≫ efG ≫ a2l
  have hExpand :
      (Ω.hom ▷ l2) ≫
          Bicategory.leftAdjointSquare.vcomp Kf.hom Kg.hom =
        raw0 := by
    change t0 ≫
        (a0l ≫
          (Wf ◁ Kg.hom) ≫ amidl ≫ (Kf.hom ▷ g) ≫ a2l) =
      raw0
    rw [hWKg, hKfG]
    dsimp only [raw0, wtCg, wJg, wEg, cfG, jfG, efG]
    simp only [Category.assoc]
  let suffixTarget :=
    wJg ≫ wEg ≫ amidl ≫ cfG ≫ jfG ≫ efG ≫ a2l
  let afterTarget :=
    outerTarget ≫ (Ω.hom ▷ e2.hom) ≫ a0e ≫ suffixTarget
  have hTargetContext : raw0 = afterTarget := by
    have hGroup :
        raw0 = (t0 ≫ a0l ≫ wtCg) ≫ suffixTarget := by
      dsimp only [raw0, suffixTarget]
      simp only [Category.assoc]
    have hReplace :
        (t0 ≫ a0l ≫ wtCg) ≫ suffixTarget =
          (outerTarget ≫ (Ω.hom ▷ e2.hom) ≫ a0e) ≫
            suffixTarget :=
      congrArg (fun z => z ≫ suffixTarget) hTargetMove
    exact hGroup.trans
      (hReplace.trans (by
        dsimp only [afterTarget, suffixTarget]
        simp only [Category.assoc]))
  let prefixMiddle :=
    outerTarget ≫ (Ω.hom ▷ e2.hom) ≫ a0e ≫ wJg
  let suffixMiddle := jfG ≫ efG ≫ a2l
  let afterMiddle :=
    prefixMiddle ≫ amide ≫ suffixMiddle
  have hMiddleContext : afterTarget = afterMiddle := by
    have hGroup :
        afterTarget =
          prefixMiddle ≫ (wEg ≫ amidl ≫ cfG) ≫ suffixMiddle := by
      dsimp only [afterTarget, prefixMiddle, suffixTarget, suffixMiddle]
      simp only [Category.assoc]
    have hReplace :
        prefixMiddle ≫ (wEg ≫ amidl ≫ cfG) ≫ suffixMiddle =
          prefixMiddle ≫ amide ≫ suffixMiddle :=
      congrArg (fun z => prefixMiddle ≫ z ≫ suffixMiddle) hMiddleMove
    exact hGroup.trans hReplace
  let prefixSource := prefixMiddle ≫ amide ≫ jfG
  let afterSource :=
    prefixSource ≫ a2e ≫ outerSource
  have hSourceContext : afterMiddle = afterSource := by
    have hGroup :
        afterMiddle = prefixSource ≫ (efG ≫ a2l) := by
      dsimp only [afterMiddle, prefixSource, suffixMiddle]
      simp only [Category.assoc]
    have hReplace :
        prefixSource ≫ (efG ≫ a2l) =
          prefixSource ≫ (a2e ≫ outerSource) :=
      congrArg (fun z => prefixSource ≫ z) hSourceMove
    exact hGroup.trans
      (hReplace.trans (by
        dsimp only [afterSource]))
  have hFoldDressed : afterSource = dressed := by
    dsimp only [afterSource, prefixSource, prefixMiddle,
      dressed, transportCore, outerTarget, outerSource,
      a0e, amide, a2e, wJg, jfG]
    simp only [Bicategory.leftAdjointSquare.vcomp, Category.assoc]
    rfl
  have hDressed :
      (Ω.hom ▷ l2) ≫
          Bicategory.leftAdjointSquare.vcomp Kf.hom Kg.hom =
        dressed :=
    hExpand.trans
      (hTargetContext.trans
        (hMiddleContext.trans (hSourceContext.trans hFoldDressed)))
  have hCoreContext : dressed = dressedAfter :=
    congrArg (fun z => outerTarget ≫ z ≫ outerSource) hTransport
  have hFold : dressedAfter = Kfg.hom := rfl
  exact hDressed.trans (hCoreContext.trans hFold)

/-- Image dressing preserves naturality for arbitrary two-cells. In particular,
this applies to the actual original pseudofunctor compositor, without equating
its source and target one-cells. -/
theorem imageTransportCounitIso_naturality
    {E0 X E1 Y : C₀}
    (e0 : SpecifiedEquivalence E0 X)
    (e1 : SpecifiedEquivalence E1 Y)
    {l0 : E0 ⟶ X} {l1 : E1 ⟶ Y}
    (i0 : l0 ≅ e0.hom) (i1 : l1 ≅ e1.hom)
    {f g : X ⟶ Y} (eta : f ⟶ g) :
    ((transportFunctor e0 e1).map eta ▷ l1) ≫
        (imageTransportCounitIso e0 e1 i0 i1 g).hom =
      (imageTransportCounitIso e0 e1 i0 i1 f).hom ≫ (l0 ◁ eta) := by
  let H := transportFunctor e0 e1
  let Wf := H.obj f
  let Wg := H.obj g
  let Weta := H.map eta
  let Kf := imageTransportCounitIso e0 e1 i0 i1 f
  let Kg := imageTransportCounitIso e0 e1 i0 i1 g
  let Cf := Wf ◁ i1.hom
  let Cg := Wg ◁ i1.hom
  let Df := (transportCounitIso e0 e1 f).hom
  let Dg := (transportCounitIso e0 e1 g).hom
  let Ef := i0.inv ▷ f
  let Eg := i0.inv ▷ g
  let v0 := Weta ▷ l1
  let v1 := Weta ▷ e1.hom
  let v2 := e0.hom ◁ eta
  let v3 := l0 ◁ eta
  let targetHom : Type v := E0 ⟶ Y
  let targetCategory : Category.{w} targetHom := inferInstance
  have hHead : v0 ≫ Cg = Cf ≫ v1 :=
    (Bicategory.whisker_exchange Weta i1.hom).symm
  have hMiddle : v1 ≫ Dg = Df ≫ v2 :=
    transportCounitIso_naturality e0 e1 eta
  have hTail : v2 ≫ Eg = Ef ≫ v3 :=
    Bicategory.whisker_exchange i0.inv eta
  have hKf : Kf.hom = Cf ≫ (Df ≫ Ef) := rfl
  have hKg : Kg.hom = Cg ≫ (Dg ≫ Eg) := rfl
  have hPaste :
      v0 ≫ (Cg ≫ (Dg ≫ Eg)) = (Cf ≫ (Df ≫ Ef)) ≫ v3 := by
    have e0 := (@Category.assoc targetHom targetCategory _ _ _ _
      v0 Cg (Dg ≫ Eg)).symm
    have e1 := congrArg (fun z => z ≫ (Dg ≫ Eg)) hHead
    have e2 := @Category.assoc targetHom targetCategory _ _ _ _
      Cf v1 (Dg ≫ Eg)
    have e3 := congrArg (fun z => Cf ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _ v1 Dg Eg).symm
    have e4 := congrArg (fun z => Cf ≫ (z ≫ Eg)) hMiddle
    have e5 := congrArg (fun z => Cf ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _ Df v2 Eg)
    have e6 := congrArg (fun z => Cf ≫ (Df ≫ z)) hTail
    have e7 := congrArg (fun z => Cf ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _ Df Ef v3).symm
    have e8 := (@Category.assoc targetHom targetCategory _ _ _ _
      Cf (Df ≫ Ef) v3).symm
    exact e0.trans (e1.trans (e2.trans (e3.trans (e4.trans
      (e5.trans (e6.trans (e7.trans e8)))))))
  have hLeft : v0 ≫ Kg.hom = v0 ≫ (Cg ≫ (Dg ≫ Eg)) :=
    congrArg (fun z => v0 ≫ z) hKg
  have hRight : Kf.hom ≫ v3 = (Cf ≫ (Df ≫ Ef)) ≫ v3 :=
    congrArg (fun z => z ≫ v3) hKf
  change v0 ≫ Kg.hom = Kf.hom ≫ v3
  exact hLeft.trans (hPaste.trans hRight.symm)

/-- Compose image-dressed transport squares across an actual isomorphism
from another representative to the composite. Both directions of that
comparison remain present until their genuine whiskered cancellation. -/
theorem imageTransportCounit_comp_of_iso
    {E0 X E1 Y E2 Z : C₀}
    (e0 : SpecifiedEquivalence E0 X)
    (e1 : SpecifiedEquivalence E1 Y)
    (e2 : SpecifiedEquivalence E2 Z)
    {l0 : E0 ⟶ X} {l1 : E1 ⟶ Y} {l2 : E2 ⟶ Z}
    (i0 : l0 ≅ e0.hom) (i1 : l1 ≅ e1.hom) (i2 : l2 ≅ e2.hom)
    (f : X ⟶ Y) (g : Y ⟶ Z) {q : X ⟶ Z} (xi : q ≅ f ≫ g) :
    ((transportFunctor e0 e2).map xi.hom ▷ l2) ≫
        ((transportMapCompIso e0 e1 e2 f g).hom ▷ l2) ≫
        Bicategory.leftAdjointSquare.vcomp
          (imageTransportCounitIso e0 e1 i0 i1 f).hom
          (imageTransportCounitIso e1 e2 i1 i2 g).hom ≫
        (l0 ◁ xi.inv) =
      (imageTransportCounitIso e0 e2 i0 i2 q).hom := by
  let H := transportFunctor e0 e2
  let Kq := imageTransportCounitIso e0 e2 i0 i2 q
  let Kfg := imageTransportCounitIso e0 e2 i0 i2 (f ≫ g)
  let Kf := imageTransportCounitIso e0 e1 i0 i1 f
  let Kg := imageTransportCounitIso e1 e2 i1 i2 g
  let cap := H.map xi.hom ▷ l2
  let omega := (transportMapCompIso e0 e1 e2 f g).hom ▷ l2
  let paste := Bicategory.leftAdjointSquare.vcomp Kf.hom Kg.hom
  let forward := l0 ◁ xi.hom
  let backward := l0 ◁ xi.inv
  let targetHom : Type v := E0 ⟶ Z
  let targetCategory : Category.{w} targetHom := inferInstance
  have hComp : omega ≫ paste = Kfg.hom :=
    imageTransportCounit_comp e0 e1 e2 i0 i1 i2 f g
  have hNat : cap ≫ Kfg.hom = Kq.hom ≫ forward :=
    imageTransportCounitIso_naturality e0 e2 i0 i2 xi.hom
  have hPair : forward ≫ backward = 𝟙 (l0 ≫ q) := by
    have hWhisker := Bicategory.whiskerLeft_comp l0 xi.hom xi.inv
    have hInverse := congrArg (fun z => l0 ◁ z) xi.hom_inv_id
    exact hWhisker.symm.trans
      (hInverse.trans (Bicategory.whiskerLeft_id l0 q))
  change cap ≫ (omega ≫ (paste ≫ backward)) = Kq.hom
  have hGroup0 : cap ≫ (omega ≫ (paste ≫ backward)) =
      cap ≫ ((omega ≫ paste) ≫ backward) :=
    congrArg (fun z => cap ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _ omega paste backward).symm
  have hCompContext : cap ≫ ((omega ≫ paste) ≫ backward) =
      cap ≫ (Kfg.hom ≫ backward) :=
    congrArg (fun z => cap ≫ (z ≫ backward)) hComp
  have hGroup1 : cap ≫ (Kfg.hom ≫ backward) =
      (cap ≫ Kfg.hom) ≫ backward :=
    (@Category.assoc targetHom targetCategory _ _ _ _ cap Kfg.hom backward).symm
  have hNatContext : (cap ≫ Kfg.hom) ≫ backward =
      (Kq.hom ≫ forward) ≫ backward :=
    congrArg (fun z => z ≫ backward) hNat
  have hGroup2 : (Kq.hom ≫ forward) ≫ backward =
      Kq.hom ≫ (forward ≫ backward) :=
    @Category.assoc targetHom targetCategory _ _ _ _ Kq.hom forward backward
  have hCancel : Kq.hom ≫ (forward ≫ backward) = Kq.hom :=
    (congrArg (fun z => Kq.hom ≫ z) hPair).trans (Category.comp_id Kq.hom)
  exact hGroup0.trans (hCompContext.trans
    (hGroup1.trans (hNatContext.trans (hGroup2.trans hCancel))))



end CategoryTheory.Bicategory.SpecifiedEquivalence
