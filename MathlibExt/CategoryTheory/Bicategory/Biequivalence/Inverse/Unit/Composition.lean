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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Unit.Basic
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.ImageTransport

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso

/-!
# Composition compatibility of the chosen inverse unit

The mapped native StrongTrans composition word reduces through the genuine
pseudofunctor compositor, image-dressed transport squares, and the original
compositor comparison. Local full faithfulness reflects the result.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

private theorem mappedSourceRhsFirstPair (K : B ⥤ᵖ C)
    {a b c d : B} (A0 : a ⟶ b) (A1 : b ⟶ c)
    (tau : c ⟶ d) (p : a ⟶ c) (mu : p ≅ A0 ≫ A1) :
    K.map₂ (mu.hom ▷ tau) ≫ K.map₂ (α_ A0 A1 tau).hom =
      (K.mapComp p tau).hom ≫
        (K.map₂ mu.hom ▷ K.map tau) ≫
        ((K.mapComp A0 A1).hom ▷ K.map tau) ≫
        (α_ (K.map A0) (K.map A1) (K.map tau)).hom ≫
        (K.map A0 ◁ (K.mapComp A1 tau).inv) ≫
        (K.mapComp A0 (A1 ≫ tau)).inv := by
  let targetHom : Type v₂ := K.obj a ⟶ K.obj d
  let targetCategory : Category.{w₂} targetHom := inferInstance
  let r0 := (K.mapComp p tau).hom
  let r1 := K.map₂ mu.hom ▷ K.map tau
  let cancelInv := (K.mapComp (A0 ≫ A1) tau).inv
  let cancelHom := (K.mapComp (A0 ≫ A1) tau).hom
  let t1 := (K.mapComp A0 A1).hom ▷ K.map tau
  let t2 := (α_ (K.map A0) (K.map A1) (K.map tau)).hom
  let t3 := K.map A0 ◁ (K.mapComp A1 tau).inv
  let t4 := (K.mapComp A0 (A1 ≫ tau)).inv
  let tail := t1 ≫ t2 ≫ t3 ≫ t4
  have h0 := K.map₂_whisker_right mu.hom tau
  change K.map₂ (mu.hom ▷ tau) = r0 ≫ r1 ≫ cancelInv at h0
  have h1 := K.map₂_associator A0 A1 tau
  change K.map₂ (α_ A0 A1 tau).hom = cancelHom ≫ tail at h1
  have hSubstitute :
      K.map₂ (mu.hom ▷ tau) ≫ K.map₂ (α_ A0 A1 tau).hom =
        (r0 ≫ (r1 ≫ cancelInv)) ≫ (cancelHom ≫ tail) :=
    congrArg₂ (fun x y => x ≫ y) h0 h1
  have hAssoc0 :
      (r0 ≫ (r1 ≫ cancelInv)) ≫ (cancelHom ≫ tail) =
        r0 ≫ ((r1 ≫ cancelInv) ≫ (cancelHom ≫ tail)) :=
    @Category.assoc targetHom targetCategory _ _ _ _
      r0 (r1 ≫ cancelInv) (cancelHom ≫ tail)
  have hAssoc1 :
      r0 ≫ ((r1 ≫ cancelInv) ≫ (cancelHom ≫ tail)) =
        r0 ≫ (r1 ≫ (cancelInv ≫ (cancelHom ≫ tail))) :=
    congrArg (fun z => r0 ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _
        r1 cancelInv (cancelHom ≫ tail))
  have hCancel : cancelInv ≫ (cancelHom ≫ tail) = tail := by
    have hAssoc :
        cancelInv ≫ (cancelHom ≫ tail) =
          (cancelInv ≫ cancelHom) ≫ tail :=
      (@Category.assoc targetHom targetCategory _ _ _ _
        cancelInv cancelHom tail).symm
    have hIso :
        (cancelInv ≫ cancelHom) ≫ tail = 𝟙 _ ≫ tail :=
      congrArg (fun z => z ≫ tail) (K.mapComp (A0 ≫ A1) tau).inv_hom_id
    have hId : 𝟙 _ ≫ tail = tail := targetCategory.id_comp tail
    exact hAssoc.trans (hIso.trans hId)
  have hContext :
      r0 ≫ (r1 ≫ (cancelInv ≫ (cancelHom ≫ tail))) =
        r0 ≫ (r1 ≫ tail) :=
    congrArg (fun z => r0 ≫ (r1 ≫ z)) hCancel
  exact hSubstitute.trans (hAssoc0.trans (hAssoc1.trans hContext))


private theorem unitComposition_mapped_second_square
    (F : B ⥤ᵖ C)
    {x y z c d : B}
    (pf : x ⟶ y) (pg : y ⟶ z)
    (s1 : y ⟶ c) (s2 : z ⟶ d) (g : c ⟶ d)
    (Ng : pg ≫ s2 ≅ s1 ≫ g)
    (Jg : F.map (pg ≫ s2) ≅ F.map (s1 ≫ g))
    {t1 t2 : F.obj y ⟶ F.obj d}
    (Bg : F.map pg ≫ F.map s2 ⟶ t1)
    (Kg : t1 ⟶ t2)
    (Rg : t2 ⟶ F.map (s1 ≫ g))
    (hImage : F.map₂ Ng.hom = Jg.hom)
    (hFactors :
      Jg.hom =
        (F.mapComp pg s2).hom ≫ Bg ≫ Kg ≫ Rg) :
    (F.map pf ◁ (F.mapComp pg s2).inv) ≫
        (F.mapComp pf (pg ≫ s2)).inv ≫
        F.map₂ (pf ◁ Ng.hom) =
      (F.map pf ◁ Bg) ≫
        (F.map pf ◁ Kg) ≫
        (F.map pf ◁ Rg) ≫
        (F.mapComp pf (s1 ≫ g)).inv := by
  have hMapped := F.map₂_whisker_left pf Ng.hom
  change F.map₂ (pf ◁ Ng.hom) =
    (F.mapComp pf (pg ≫ s2)).hom ≫
      (F.map pf ◁ F.map₂ Ng.hom) ≫
      (F.mapComp pf (s1 ≫ g)).inv at hMapped
  rw [hMapped, hImage, hFactors]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_inv_hom_assoc]

/-- Exact mapped inverse-associator, right-whiskered naturality, and final
associator seam. All pseudofunctor compositor caps remain literal until their
adjacent inverse/hom pairs cancel. -/
private theorem unitComposition_mapped_final_square
    (F : B ⥤ᵖ C)
    {x y c₀ c₁ c₂ : B}
    (pf : x ⟶ y) (s₀ : x ⟶ c₀) (s₁ : y ⟶ c₁)
    (f : c₀ ⟶ c₁) (g : c₁ ⟶ c₂)
    (Nf : pf ≫ s₁ ≅ s₀ ≫ f)
    (Jf : F.map (pf ≫ s₁) ≅ F.map (s₀ ≫ f))
    {t₁ : F.obj x ⟶ F.obj c₁}
    (Bf : F.map pf ≫ F.map s₁ ⟶ t₁)
    (Kf : t₁ ⟶ (F.map s₀ ≫ F.map f))
    (hImage : F.map₂ Nf.hom = Jf.hom)
    (hFactors :
      Jf.hom =
        (F.mapComp pf s₁).hom ≫ Bf ≫ Kf ≫
          (F.mapComp s₀ f).inv) :
    (F.map pf ◁ (F.mapComp s₁ g).inv) ≫
        (F.mapComp pf (s₁ ≫ g)).inv ≫
        F.map₂ (α_ pf s₁ g).inv ≫
        F.map₂ (Nf.hom ▷ g) ≫
        F.map₂ (α_ s₀ f g).hom =
      (α_ (F.map pf) (F.map s₁) (F.map g)).inv ≫
        (Bf ▷ F.map g) ≫
        (Kf ▷ F.map g) ≫
        (α_ (F.map s₀) (F.map f) (F.map g)).hom ≫
        (F.map s₀ ◁ (F.mapComp f g).inv) ≫
        (F.mapComp s₀ (f ≫ g)).inv := by
  have hAssocInv := F.map₂_associator_inv pf s₁ g
  have hWhisker := F.map₂_whisker_right Nf.hom g
  have hAssocFinal := F.map₂_associator s₀ f g
  rw [hAssocInv, hWhisker, hImage, hFactors, hAssocFinal]
  simp only [Pseudofunctor.assocRHS, Iso.trans_inv, Iso.symm_inv,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv,
    Bicategory.comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
    Bicategory.whiskerLeft_inv_hom_assoc, Bicategory.inv_hom_whiskerRight_assoc]

/-- Move an inverse middle comparison through an associator and cancel it
against the matching hom after right whiskering. -/
private theorem unitComposition_cancel_middle_comparison
    {a b c d : C} (X : a ⟶ b) {Y Z : b ⟶ c}
    (k : Z ≅ Y) (T : c ⟶ d) :
    ((X ◁ k.inv) ▷ T) ≫ (α_ X Z T).hom ≫
        (X ◁ (k.hom ▷ T)) =
      (α_ X Y T).hom := by
  have hNat := Bicategory.associator_naturality_middle X k.inv T
  have hPair : (k.inv ▷ T) ≫ (k.hom ▷ T) = 𝟙 (Y ≫ T) :=
    Bicategory.inv_hom_whiskerRight k T
  have hInner :
      (X ◁ (k.inv ▷ T)) ≫ (X ◁ (k.hom ▷ T)) =
        𝟙 (X ≫ (Y ≫ T)) := by
    calc
      (X ◁ (k.inv ▷ T)) ≫ (X ◁ (k.hom ▷ T)) =
          X ◁ ((k.inv ▷ T) ≫ (k.hom ▷ T)) :=
        (Bicategory.whiskerLeft_comp X (k.inv ▷ T) (k.hom ▷ T)).symm
      _ = X ◁ 𝟙 (Y ≫ T) := congrArg (fun z => X ◁ z) hPair
      _ = 𝟙 (X ≫ (Y ≫ T)) := Bicategory.whiskerLeft_id X (Y ≫ T)
  calc
    ((X ◁ k.inv) ▷ T) ≫ (α_ X Z T).hom ≫
        (X ◁ (k.hom ▷ T)) =
      (((X ◁ k.inv) ▷ T) ≫ (α_ X Z T).hom) ≫
        (X ◁ (k.hom ▷ T)) :=
      (Category.assoc ((X ◁ k.inv) ▷ T) (α_ X Z T).hom
        (X ◁ (k.hom ▷ T))).symm
    _ = ((α_ X Y T).hom ≫ (X ◁ (k.inv ▷ T))) ≫
        (X ◁ (k.hom ▷ T)) :=
      congrArg (fun z => z ≫ (X ◁ (k.hom ▷ T))) hNat
    _ = (α_ X Y T).hom ≫
        ((X ◁ (k.inv ▷ T)) ≫ (X ◁ (k.hom ▷ T))) :=
      Category.assoc _ _ _
    _ = (α_ X Y T).hom ≫ 𝟙 (X ≫ (Y ≫ T)) :=
      congrArg (fun z => (α_ X Y T).hom ≫ z) hInner
    _ = (α_ X Y T).hom := Category.comp_id _

/-- Move an inverse left comparison through a square bounded by two
associators and cancel it against the matching hom. -/
private theorem unitComposition_cancel_left_comparison
    {a b c c' d : C} {X₀ X₁ : a ⟶ b} (k : X₁ ≅ X₀)
    (Y : b ⟶ c) (T : c ⟶ d)
    (U : b ⟶ c') (V : c' ⟶ d)
    (K : Y ≫ T ⟶ U ≫ V) :
    ((k.inv ▷ Y) ▷ T) ≫
        (α_ X₁ Y T).hom ≫
        (X₁ ◁ K) ≫
        (α_ X₁ U V).inv ≫
        ((k.hom ▷ U) ▷ V) =
      (α_ X₀ Y T).hom ≫
        (X₀ ◁ K) ≫
        (α_ X₀ U V).inv := by
  let d0 := (k.inv ▷ Y) ▷ T
  let a1 := (α_ X₁ Y T).hom
  let a0 := (α_ X₀ Y T).hom
  let d1 := k.inv ▷ (Y ≫ T)
  let y1 := X₁ ◁ K
  let y0 := X₀ ◁ K
  let d2 := k.inv ▷ (U ≫ V)
  let a3 := (α_ X₁ U V).inv
  let a2 := (α_ X₀ U V).inv
  let d3 := (k.inv ▷ U) ▷ V
  let d4 := (k.hom ▷ U) ▷ V
  let targetHom : Type v₂ := a ⟶ d
  let targetCategory : Category.{w₂} targetHom := inferInstance
  have hLeft : d0 ≫ a1 = a0 ≫ d1 :=
    Bicategory.associator_naturality_left k.inv Y T
  have hExchange : d1 ≫ y1 = y0 ≫ d2 :=
    (Bicategory.whisker_exchange k.inv K).symm
  have hInv : d2 ≫ a3 = a2 ≫ d3 :=
    Bicategory.associator_inv_naturality_left k.inv U V
  have hSingle : (k.inv ▷ U) ≫ (k.hom ▷ U) = 𝟙 (X₀ ≫ U) := by
    have hCombine := Bicategory.comp_whiskerRight k.inv k.hom U
    have hPair := congrArg (fun z => z ▷ U) k.inv_hom_id
    exact hCombine.symm.trans
      (hPair.trans (Bicategory.id_whiskerRight X₀ U))
  have hPair : d3 ≫ d4 = 𝟙 ((X₀ ≫ U) ≫ V) := by
    have hCombine := Bicategory.comp_whiskerRight (k.inv ▷ U) (k.hom ▷ U) V
    have hRight := congrArg (fun z => z ▷ V) hSingle
    exact hCombine.symm.trans
      (hRight.trans (Bicategory.id_whiskerRight (X₀ ≫ U) V))
  change d0 ≫ (a1 ≫ (y1 ≫ (a3 ≫ d4))) = a0 ≫ (y0 ≫ a2)
  have e0 := (@Category.assoc targetHom targetCategory _ _ _ _
    d0 a1 (y1 ≫ (a3 ≫ d4))).symm
  have e1 := congrArg (fun z => z ≫ (y1 ≫ (a3 ≫ d4))) hLeft
  have e2 := @Category.assoc targetHom targetCategory _ _ _ _
    a0 d1 (y1 ≫ (a3 ≫ d4))
  have e3 := congrArg (fun z => a0 ≫ z)
    (@Category.assoc targetHom targetCategory _ _ _ _ d1 y1 (a3 ≫ d4)).symm
  have e4 := congrArg (fun z => a0 ≫ (z ≫ (a3 ≫ d4))) hExchange
  have e5 := congrArg (fun z => a0 ≫ z)
    (@Category.assoc targetHom targetCategory _ _ _ _ y0 d2 (a3 ≫ d4))
  have e6 := congrArg (fun z => a0 ≫ (y0 ≫ z))
    (@Category.assoc targetHom targetCategory _ _ _ _ d2 a3 d4).symm
  have e7 := congrArg (fun z => a0 ≫ (y0 ≫ (z ≫ d4))) hInv
  have e8 := congrArg (fun z => a0 ≫ (y0 ≫ z))
    (@Category.assoc targetHom targetCategory _ _ _ _ a2 d3 d4)
  have e9 := congrArg (fun z => a0 ≫ (y0 ≫ (a2 ≫ z))) hPair
  have e10 := congrArg (fun z => a0 ≫ (y0 ≫ z)) (Category.comp_id a2)
  exact e0.trans (e1.trans (e2.trans (e3.trans (e4.trans
    (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10)))))))))


end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- Exact image word of the composite pseudofunctor's compositor hom. -/
private theorem unitCompositeMapCompImage_hom
    (hF : F.IsBiequivalence) {b₀ b₁ b₂ : B}
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    let G := inversePseudofunctor hF
    let p_f := G.map (F.map f)
    let p_g := G.map (F.map g)
    let κfg := inversePrelaxMapIso hF (F.map (f ≫ g))
    let κf := inversePrelaxMapIso hF (F.map f)
    let κg := inversePrelaxMapIso hF (F.map g)
    let Ω := homTransportMapCompIso hF (F.map f) (F.map g)
    let Wg := (homTransport hF (F.obj b₁) (F.obj b₂)).obj (F.map g)
    F.map₂ (((F.comp G).mapComp f g).hom) =
      κfg.hom ≫
        (homTransport hF (F.obj b₀) (F.obj b₂)).map (F.mapComp f g).hom ≫
        Ω.hom ≫
        (κf.inv ▷ Wg) ≫
        (F.map p_f ◁ κg.inv) ≫
        (F.mapComp p_f p_g).inv := by
  let G := inversePseudofunctor hF
  let p_f := G.map (F.map f)
  let p_g := G.map (F.map g)
  let κfg := inversePrelaxMapIso hF (F.map (f ≫ g))
  let κpair := inversePrelaxMapIso hF (F.map f ≫ F.map g)
  let κf := inversePrelaxMapIso hF (F.map f)
  let κg := inversePrelaxMapIso hF (F.map g)
  let Ω := homTransportMapCompIso hF (F.map f) (F.map g)
  let Wg := (homTransport hF (F.obj b₁) (F.obj b₂)).obj (F.map g)
  let transportMap :=
    (homTransport hF (F.obj b₀) (F.obj b₂)).map (F.mapComp f g).hom
  let targetHom : Type v₂ :=
    F.obj (G.obj (F.obj b₀)) ⟶ F.obj (G.obj (F.obj b₂))
  let targetCategory : Category.{w₂} targetHom := inferInstance
  let mappedSource := F.map₂ (G.map₂ (F.mapComp f g).hom)
  let mappedCap := F.map₂ (G.mapComp (F.map f) (F.map g)).hom
  let suffix :=
    Ω.hom ≫
      (κf.inv ▷ Wg) ≫
      (F.map p_f ◁ κg.inv) ≫
      (F.mapComp p_f p_g).inv
  have hCompositeCap :
      ((F.comp G).mapComp f g).hom =
        G.map₂ (F.mapComp f g).hom ≫
          (G.mapComp (F.map f) (F.map g)).hom :=
    rfl
  have hMapCompWord :
      F.map₂ (inversePrelaxMapCompIso hF (F.map f) (F.map g)).hom =
        κpair.hom ≫ suffix := by
    have hLift := inversePrelaxMapCompIso_hom_map hF (F.map f) (F.map g)
    have hImage := inversePrelaxMapCompImageIso_hom hF (F.map f) (F.map g)
    change F.map₂ (inversePrelaxMapCompIso hF (F.map f) (F.map g)).hom =
      (inversePrelaxMapCompImageIso hF (F.map f) (F.map g)).hom at hLift
    change (inversePrelaxMapCompImageIso hF (F.map f) (F.map g)).hom =
      κpair.hom ≫ suffix at hImage
    exact hLift.trans hImage
  have hGMapComp :
      mappedCap =
        F.map₂ (inversePrelaxMapCompIso hF (F.map f) (F.map g)).hom :=
    congrArg (fun I => F.map₂ I.hom)
      (inversePseudofunctor_mapComp hF (F.map f) (F.map g))
  have hκ :
      mappedSource ≫ κpair.hom = κfg.hom ≫ transportMap := by
    exact inversePrelaxMapIso_naturality hF (F.mapComp f g).hom
  change F.map₂ (((F.comp G).mapComp f g).hom) =
    κfg.hom ≫ transportMap ≫ suffix
  have hMappedCap := congrArg (fun η => F.map₂ η) hCompositeCap
  have hMapComp := F.toPrelaxFunctor.map₂_comp
    (G.map₂ (F.mapComp f g).hom)
    (G.mapComp (F.map f) (F.map g)).hom
  have hExpose : F.map₂ (((F.comp G).mapComp f g).hom) =
      mappedSource ≫ mappedCap :=
    hMappedCap.trans hMapComp
  have hLiftCap : mappedCap = κpair.hom ≫ suffix :=
    hGMapComp.trans hMapCompWord
  have hLiftContext : mappedSource ≫ mappedCap =
      mappedSource ≫ (κpair.hom ≫ suffix) :=
    congrArg (fun z => mappedSource ≫ z) hLiftCap
  have hGroup : mappedSource ≫ (κpair.hom ≫ suffix) =
      (mappedSource ≫ κpair.hom) ≫ suffix :=
    (@Category.assoc targetHom targetCategory _ _ _ _
      mappedSource κpair.hom suffix).symm
  have hKappaContext : (mappedSource ≫ κpair.hom) ≫ suffix =
      (κfg.hom ≫ transportMap) ≫ suffix :=
    congrArg (fun z => z ≫ suffix) hκ
  have hFinal : (κfg.hom ≫ transportMap) ≫ suffix =
      κfg.hom ≫ transportMap ≫ suffix :=
    @Category.assoc targetHom targetCategory _ _ _ _
      κfg.hom transportMap suffix
  exact hExpose.trans
    (hLiftContext.trans (hGroup.trans (hKappaContext.trans hFinal)))

/-- Mapping the source compositor whiskered by the final component, followed
by the source associator, cancels exactly the two compositor pairs generated by
pseudofunctoriality. -/
private theorem unitComposition_cap_associator_prefix
    (hF : F.IsBiequivalence) {b₀ b₁ b₂ : B}
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂)
    (s₂ : (inversePseudofunctor hF).obj (F.obj b₂) ⟶ b₂) :
    let G := inversePseudofunctor hF
    let pf := G.map (F.map f)
    let pg := G.map (F.map g)
    let pfg := G.map (F.map (f ≫ g))
    let κfg := inversePrelaxMapIso hF (F.map (f ≫ g))
    let κf := inversePrelaxMapIso hF (F.map f)
    let κg := inversePrelaxMapIso hF (F.map g)
    let Ω := homTransportMapCompIso hF (F.map f) (F.map g)
    let Wg := (homTransport hF (F.obj b₁) (F.obj b₂)).obj (F.map g)
    let transportMap :=
      (homTransport hF (F.obj b₀) (F.obj b₂)).map (F.mapComp f g).hom
    F.map₂ (((F.comp G).mapComp f g).hom ▷ s₂) ≫
        F.map₂ (α_ pf pg s₂).hom =
      (F.mapComp pfg s₂).hom ≫
        (κfg.hom ▷ F.map s₂) ≫
        (transportMap ▷ F.map s₂) ≫
        (Ω.hom ▷ F.map s₂) ≫
        ((κf.inv ▷ Wg) ▷ F.map s₂) ≫
        ((F.map pf ◁ κg.inv) ▷ F.map s₂) ≫
        (α_ (F.map pf) (F.map pg) (F.map s₂)).hom ≫
        (F.map pf ◁ (F.mapComp pg s₂).inv) ≫
        (F.mapComp pf (pg ≫ s₂)).inv := by
  let G := inversePseudofunctor hF
  let pf := G.map (F.map f)
  let pg := G.map (F.map g)
  let pfg := G.map (F.map (f ≫ g))
  let κfg := inversePrelaxMapIso hF (F.map (f ≫ g))
  let κf := inversePrelaxMapIso hF (F.map f)
  let κg := inversePrelaxMapIso hF (F.map g)
  let Ω := homTransportMapCompIso hF (F.map f) (F.map g)
  let Wg := (homTransport hF (F.obj b₁) (F.obj b₂)).obj (F.map g)
  let transportMap :=
    (homTransport hF (F.obj b₀) (F.obj b₂)).map (F.mapComp f g).hom
  let mu := (F.comp G).mapComp f g
  let Fs := F.map s₂
  let A := (F.mapComp pfg s₂).hom
  let c0 := κfg.hom
  let c1 := transportMap
  let c2 := Ω.hom
  let c3 := κf.inv ▷ Wg
  let c4 := F.map pf ◁ κg.inv
  let c5 := (F.mapComp pf pg).inv
  let c0W := c0 ▷ Fs
  let c1W := c1 ▷ Fs
  let c2W := c2 ▷ Fs
  let c3W := c3 ▷ Fs
  let c4W := c4 ▷ Fs
  let c5W := c5 ▷ Fs
  let cancelHomW := (F.mapComp pf pg).hom ▷ Fs
  let tail :=
    (α_ (F.map pf) (F.map pg) Fs).hom ≫
      (F.map pf ◁ (F.mapComp pg s₂).inv) ≫
      (F.mapComp pf (pg ≫ s₂)).inv
  let capTail4 := c4 ≫ c5
  let capTail3 := c3 ≫ capTail4
  let capTail2 := c2 ≫ capTail3
  let capTail1 := c1 ≫ capTail2
  let targetHom : Type v₂ := F.obj (G.obj (F.obj b₀)) ⟶ F.obj b₂
  let targetCategory : Category.{w₂} targetHom := inferInstance
  have hFirst := Pseudofunctor.mappedSourceRhsFirstPair
    F pf pg s₂ pfg mu
  change F.map₂ (mu.hom ▷ s₂) ≫ F.map₂ (α_ pf pg s₂).hom =
    A ≫ ((F.map₂ mu.hom ▷ Fs) ≫ (cancelHomW ≫ tail)) at hFirst
  have hCap := unitCompositeMapCompImage_hom hF f g
  change F.map₂ mu.hom = c0 ≫ capTail1 at hCap
  have hCapWhiskeredRaw := congrArg (fun z => z ▷ Fs) hCap
  have hDistribute0 :
      ((c0 ≫ capTail1) ▷ Fs) = c0W ≫ (capTail1 ▷ Fs) :=
    Bicategory.comp_whiskerRight c0 capTail1 Fs
  have hDistribute1 :
      (capTail1 ▷ Fs) = c1W ≫ (capTail2 ▷ Fs) :=
    Bicategory.comp_whiskerRight c1 capTail2 Fs
  have hDistribute2 :
      (capTail2 ▷ Fs) = c2W ≫ (capTail3 ▷ Fs) :=
    Bicategory.comp_whiskerRight c2 capTail3 Fs
  have hDistribute3 :
      (capTail3 ▷ Fs) = c3W ≫ (capTail4 ▷ Fs) :=
    Bicategory.comp_whiskerRight c3 capTail4 Fs
  have hDistribute4 :
      (capTail4 ▷ Fs) = c4W ≫ c5W :=
    Bicategory.comp_whiskerRight c4 c5 Fs
  have hDistribute1Context :
      c0W ≫ (capTail1 ▷ Fs) =
        c0W ≫ (c1W ≫ (capTail2 ▷ Fs)) :=
    congrArg (fun z => c0W ≫ z) hDistribute1
  have hDistribute2Context :
      c0W ≫ (c1W ≫ (capTail2 ▷ Fs)) =
        c0W ≫ (c1W ≫ (c2W ≫ (capTail3 ▷ Fs))) :=
    congrArg (fun z => c0W ≫ (c1W ≫ z)) hDistribute2
  have hDistribute3Context :
      c0W ≫ (c1W ≫ (c2W ≫ (capTail3 ▷ Fs))) =
        c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ (capTail4 ▷ Fs)))) :=
    congrArg (fun z => c0W ≫ (c1W ≫ (c2W ≫ z))) hDistribute3
  have hDistribute4Context :
      c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ (capTail4 ▷ Fs)))) =
        c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ (c4W ≫ c5W)))) :=
    congrArg
      (fun z => c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ z)))) hDistribute4
  have hCapWhiskered :
      F.map₂ mu.hom ▷ Fs =
        c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ (c4W ≫ c5W)))) :=
    hCapWhiskeredRaw.trans
      (hDistribute0.trans
        (hDistribute1Context.trans
          (hDistribute2Context.trans
            (hDistribute3Context.trans hDistribute4Context))))
  have hCapContext :
      A ≫ ((F.map₂ mu.hom ▷ Fs) ≫ (cancelHomW ≫ tail)) =
        A ≫
          ((c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ (c4W ≫ c5W))))) ≫
            (cancelHomW ≫ tail)) :=
    congrArg (fun z => A ≫ (z ≫ (cancelHomW ≫ tail))) hCapWhiskered
  have hCapGroup :
      (c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ (c4W ≫ c5W))))) ≫
          (cancelHomW ≫ tail) =
        c0W ≫
          (c1W ≫
            (c2W ≫
              (c3W ≫ (c4W ≫ (c5W ≫ (cancelHomW ≫ tail)))))) := by
    calc
      (c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ (c4W ≫ c5W))))) ≫
          (cancelHomW ≫ tail) =
        c0W ≫
          ((c1W ≫ (c2W ≫ (c3W ≫ (c4W ≫ c5W)))) ≫
            (cancelHomW ≫ tail)) :=
        @Category.assoc targetHom targetCategory _ _ _ _
          c0W (c1W ≫ (c2W ≫ (c3W ≫ (c4W ≫ c5W))))
          (cancelHomW ≫ tail)
      _ = c0W ≫
          (c1W ≫
            ((c2W ≫ (c3W ≫ (c4W ≫ c5W))) ≫
              (cancelHomW ≫ tail))) :=
        congrArg (fun z => c0W ≫ z)
          (@Category.assoc targetHom targetCategory _ _ _ _
            c1W (c2W ≫ (c3W ≫ (c4W ≫ c5W)))
            (cancelHomW ≫ tail))
      _ = c0W ≫
          (c1W ≫
            (c2W ≫
              ((c3W ≫ (c4W ≫ c5W)) ≫ (cancelHomW ≫ tail)))) :=
        congrArg (fun z => c0W ≫ (c1W ≫ z))
          (@Category.assoc targetHom targetCategory _ _ _ _
            c2W (c3W ≫ (c4W ≫ c5W)) (cancelHomW ≫ tail))
      _ = c0W ≫
          (c1W ≫
            (c2W ≫
              (c3W ≫ ((c4W ≫ c5W) ≫ (cancelHomW ≫ tail))))) :=
        congrArg (fun z => c0W ≫ (c1W ≫ (c2W ≫ z)))
          (@Category.assoc targetHom targetCategory _ _ _ _
            c3W (c4W ≫ c5W) (cancelHomW ≫ tail))
      _ = c0W ≫
          (c1W ≫
            (c2W ≫
              (c3W ≫ (c4W ≫ (c5W ≫ (cancelHomW ≫ tail)))))) :=
        congrArg (fun z => c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ z))))
          (@Category.assoc targetHom targetCategory _ _ _ _
            c4W c5W (cancelHomW ≫ tail))
  have hGroupContext :
      A ≫
          ((c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ (c4W ≫ c5W))))) ≫
            (cancelHomW ≫ tail)) =
        A ≫
          (c0W ≫
            (c1W ≫
              (c2W ≫
                (c3W ≫ (c4W ≫ (c5W ≫ (cancelHomW ≫ tail))))))) :=
    congrArg (fun z => A ≫ z) hCapGroup
  have hPair : c5W ≫ cancelHomW = 𝟙 _ :=
    Bicategory.inv_hom_whiskerRight (F.mapComp pf pg) Fs
  have hCancel : c5W ≫ (cancelHomW ≫ tail) = tail := by
    have hAssoc : c5W ≫ (cancelHomW ≫ tail) =
        (c5W ≫ cancelHomW) ≫ tail :=
      (@Category.assoc targetHom targetCategory _ _ _ _
        c5W cancelHomW tail).symm
    have hIdentity : (c5W ≫ cancelHomW) ≫ tail = 𝟙 _ ≫ tail :=
      congrArg (fun z => z ≫ tail) hPair
    exact hAssoc.trans (hIdentity.trans (Category.id_comp tail))
  have hCancelContext :
      A ≫
          (c0W ≫
            (c1W ≫
              (c2W ≫
                (c3W ≫ (c4W ≫ (c5W ≫ (cancelHomW ≫ tail))))))) =
        A ≫
          (c0W ≫
            (c1W ≫ (c2W ≫ (c3W ≫ (c4W ≫ tail))))) :=
    congrArg
      (fun z => A ≫
        (c0W ≫ (c1W ≫ (c2W ≫ (c3W ≫ (c4W ≫ z)))))) hCancel
  exact hFirst.trans
    (hCapContext.trans (hGroupContext.trans hCancelContext))

/-- Complete native F-coherence reduction of the mapped unit-composition RHS.
The comparison between `F.map (f ≫ g)` and `F.map f ≫ F.map g` remains as an
actual transport map and a trailing inverse compositor. -/
private theorem unitComposition_mapped_native_rhs
    (hF : F.IsBiequivalence) {b₀ b₁ b₂ : B}
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    let G := inversePseudofunctor hF
    let pf := G.map (F.map f)
    let pg := G.map (F.map g)
    let pfg := G.map (F.map (f ≫ g))
    let s₀ := (unitPointEquivalence hF b₀).hom
    let s₁ := (unitPointEquivalence hF b₁).hom
    let s₂ := (unitPointEquivalence hF b₂).hom
    let Nf := unitNaturalityIso hF f
    let Ng := unitNaturalityIso hF g
    let κfg := inversePrelaxMapIso hF (F.map (f ≫ g))
    let Ω := homTransportMapCompIso hF (F.map f) (F.map g)
    let transportMap :=
      (homTransport hF (F.obj b₀) (F.obj b₂)).map (F.mapComp f g).hom
    let Wf := (homTransport hF (F.obj b₀) (F.obj b₁)).obj (F.map f)
    let Wg := (homTransport hF (F.obj b₁) (F.obj b₂)).obj (F.map g)
    let ef₀ := unitPointHomImageIso hF b₀
    let ef₁ := unitPointHomImageIso hF b₁
    let ef₂ := unitPointHomImageIso hF b₂
    let Kf :=
      (Wf ◁ ef₁.hom) ≫
        (Bicategory.SpecifiedEquivalence.transportCounitIso
          (objObjPreimageEquivalence hF (F.obj b₀)).toSpecified
          (objObjPreimageEquivalence hF (F.obj b₁)).toSpecified
          (F.map f)).hom ≫
        (ef₀.inv ▷ F.map f)
    let Kg :=
      (Wg ◁ ef₂.hom) ≫
        (Bicategory.SpecifiedEquivalence.transportCounitIso
          (objObjPreimageEquivalence hF (F.obj b₁)).toSpecified
          (objObjPreimageEquivalence hF (F.obj b₂)).toSpecified
          (F.map g)).hom ≫
        (ef₁.inv ▷ F.map g)
    let nativeWord :=
      (((F.comp G).mapComp f g).hom ▷ s₂) ≫
        (α_ pf pg s₂).hom ≫
        (pf ◁ Ng.hom) ≫
        (α_ pf s₁ g).inv ≫
        (Nf.hom ▷ g) ≫
        (α_ s₀ f g).hom
    F.map₂ nativeWord =
      (F.mapComp pfg s₂).hom ≫
        (κfg.hom ▷ F.map s₂) ≫
        (transportMap ▷ F.map s₂) ≫
        (((Ω.hom ▷ F.map s₂) ≫
          Bicategory.leftAdjointSquare.vcomp Kf Kg) ≫
          (F.map s₀ ◁ (F.mapComp f g).inv) ≫
          (F.mapComp s₀ (f ≫ g)).inv) := by
  let G := inversePseudofunctor hF
  let pf := G.map (F.map f)
  let pg := G.map (F.map g)
  let pfg := G.map (F.map (f ≫ g))
  let s₀ := (unitPointEquivalence hF b₀).hom
  let s₁ := (unitPointEquivalence hF b₁).hom
  let s₂ := (unitPointEquivalence hF b₂).hom
  let Nf := unitNaturalityIso hF f
  let Ng := unitNaturalityIso hF g
  let Jf := unitNaturalityImageIso hF f
  let Jg := unitNaturalityImageIso hF g
  let κfg := inversePrelaxMapIso hF (F.map (f ≫ g))
  let κf := inversePrelaxMapIso hF (F.map f)
  let κg := inversePrelaxMapIso hF (F.map g)
  let Ω := homTransportMapCompIso hF (F.map f) (F.map g)
  let transportMap :=
    (homTransport hF (F.obj b₀) (F.obj b₂)).map (F.mapComp f g).hom
  let Wf := (homTransport hF (F.obj b₀) (F.obj b₁)).obj (F.map f)
  let Wg := (homTransport hF (F.obj b₁) (F.obj b₂)).obj (F.map g)
  let ef₀ := unitPointHomImageIso hF b₀
  let ef₁ := unitPointHomImageIso hF b₁
  let ef₂ := unitPointHomImageIso hF b₂
  let Df :=
    (Bicategory.SpecifiedEquivalence.transportCounitIso
      (objObjPreimageEquivalence hF (F.obj b₀)).toSpecified
      (objObjPreimageEquivalence hF (F.obj b₁)).toSpecified
      (F.map f)).hom
  let Dg :=
    (Bicategory.SpecifiedEquivalence.transportCounitIso
      (objObjPreimageEquivalence hF (F.obj b₁)).toSpecified
      (objObjPreimageEquivalence hF (F.obj b₂)).toSpecified
      (F.map g)).hom
  let Kf := (Wf ◁ ef₁.hom) ≫ Df ≫ (ef₀.inv ▷ F.map f)
  let Kg := (Wg ◁ ef₂.hom) ≫ Dg ≫ (ef₁.inv ▷ F.map g)
  let Bf := κf.hom ▷ F.map s₁
  let Bg := κg.hom ▷ F.map s₂
  let Rf := (F.mapComp s₀ f).inv
  let Rg := (F.mapComp s₁ g).inv
  let Rfg := (F.mapComp s₀ (f ≫ g)).inv
  let Afg := (F.mapComp pfg s₂).hom
  let Bfg := κfg.hom ▷ F.map s₂
  let transportW := transportMap ▷ F.map s₂
  let omegaW := Ω.hom ▷ F.map s₂
  let kfInvW := (κf.inv ▷ Wg) ▷ F.map s₂
  let kgInvW := (F.map pf ◁ κg.inv) ▷ F.map s₂
  let alphaPg := (α_ (F.map pf) (F.map pg) (F.map s₂)).hom
  let alphaWg := (α_ (F.map pf) Wg (F.map s₂)).hom
  let alphaF := (α_ (F.map pf) (F.map s₁) (F.map g)).inv
  let alphaWf := (α_ Wf (F.map s₁) (F.map g)).inv
  let alphaFinal := (α_ (F.map s₀) (F.map f) (F.map g)).hom
  let finalComp := F.map s₀ ◁ (F.mapComp f g).inv
  let native₀ := ((F.comp G).mapComp f g).hom ▷ s₂
  let native₁ := (α_ pf pg s₂).hom
  let native₂ := pf ◁ Ng.hom
  let native₃ := (α_ pf s₁ g).inv
  let native₄ := Nf.hom ▷ g
  let native₅ := (α_ s₀ f g).hom
  let nativeWord :=
    native₀ ≫ native₁ ≫ native₂ ≫ native₃ ≫ native₄ ≫ native₅
  let m₀ := F.map₂ native₀
  let m₁ := F.map₂ native₁
  let m₂ := F.map₂ native₂
  let m₃ := F.map₂ native₃
  let m₄ := F.map₂ native₄
  let m₅ := F.map₂ native₅
  let x₀ := F.map pf ◁ (F.mapComp pg s₂).inv
  let x₁ := (F.mapComp pf (pg ≫ s₂)).inv
  let y₀ := F.map pf ◁ Bg
  let y₁ := F.map pf ◁ Kg
  let y₂ := F.map pf ◁ Rg
  let y₃ := (F.mapComp pf (s₁ ≫ g)).inv
  let targetHom : Type v₂ := F.obj (G.obj (F.obj b₀)) ⟶ F.obj b₂
  let targetCategory : Category.{w₂} targetHom := inferInstance
  have hExpose : F.map₂ nativeWord =
      m₀ ≫ (m₁ ≫ (m₂ ≫ (m₃ ≫ (m₄ ≫ m₅)))) := by
    have h0 := F.toPrelaxFunctor.map₂_comp native₀
      (native₁ ≫ (native₂ ≫ (native₃ ≫ (native₄ ≫ native₅))))
    have h1 := F.toPrelaxFunctor.map₂_comp native₁
      (native₂ ≫ (native₃ ≫ (native₄ ≫ native₅)))
    have h2 := F.toPrelaxFunctor.map₂_comp native₂
      (native₃ ≫ (native₄ ≫ native₅))
    have h3 := F.toPrelaxFunctor.map₂_comp native₃ (native₄ ≫ native₅)
    have h4 := F.toPrelaxFunctor.map₂_comp native₄ native₅
    have e1 := congrArg (fun z => m₀ ≫ z) h1
    have e2 := congrArg (fun z => m₀ ≫ (m₁ ≫ z)) h2
    have e3 := congrArg (fun z => m₀ ≫ (m₁ ≫ (m₂ ≫ z))) h3
    have e4 := congrArg (fun z => m₀ ≫ (m₁ ≫ (m₂ ≫ (m₃ ≫ z)))) h4
    exact h0.trans (e1.trans (e2.trans (e3.trans e4)))
  have hPrefix := unitComposition_cap_associator_prefix hF f g s₂
  change m₀ ≫ m₁ =
    Afg ≫ Bfg ≫ transportW ≫ omegaW ≫ kfInvW ≫ kgInvW ≫
      alphaPg ≫ x₀ ≫ x₁ at hPrefix
  have hJgRaw := unitNaturalityImageIso_hom hF g
  change Jg.hom =
    (F.mapComp pg s₂).hom ≫ Bg ≫
      (Wg ◁ ef₂.hom) ≫ Dg ≫ (ef₁.inv ▷ F.map g) ≫ Rg at hJgRaw
  have hJg : Jg.hom = (F.mapComp pg s₂).hom ≫ Bg ≫ Kg ≫ Rg := by
    let homG : Type v₂ := F.obj (G.obj (F.obj b₁)) ⟶ F.obj b₂
    let categoryG : Category.{w₂} homG := inferInstance
    let Cg := Wg ◁ ef₂.hom
    let Eg := ef₁.inv ▷ F.map g
    have hD := (@Category.assoc homG categoryG _ _ _ _ Dg Eg Rg).symm
    have hC : Cg ≫ (Dg ≫ (Eg ≫ Rg)) = Kg ≫ Rg :=
      (congrArg (fun z => Cg ≫ z) hD).trans
        ((@Category.assoc homG categoryG _ _ _ _ Cg (Dg ≫ Eg) Rg).symm)
    exact hJgRaw.trans
      (congrArg (fun z => (F.mapComp pg s₂).hom ≫ (Bg ≫ z)) hC)
  have hNg : F.map₂ Ng.hom = Jg.hom :=
    unitNaturalityIso_hom_map hF g
  have hSecond := Pseudofunctor.unitComposition_mapped_second_square
    F pf pg s₁ s₂ g Ng Jg Bg Kg Rg hNg hJg
  change x₀ ≫ x₁ ≫ m₂ = y₀ ≫ y₁ ≫ y₂ ≫ y₃ at hSecond
  have hJfRaw := unitNaturalityImageIso_hom hF f
  change Jf.hom =
    (F.mapComp pf s₁).hom ≫ Bf ≫
      (Wf ◁ ef₁.hom) ≫ Df ≫ (ef₀.inv ▷ F.map f) ≫ Rf at hJfRaw
  have hJf : Jf.hom = (F.mapComp pf s₁).hom ≫ Bf ≫ Kf ≫ Rf := by
    let homF : Type v₂ := F.obj (G.obj (F.obj b₀)) ⟶ F.obj b₁
    let categoryF : Category.{w₂} homF := inferInstance
    let Cf := Wf ◁ ef₁.hom
    let Ef := ef₀.inv ▷ F.map f
    have hD := (@Category.assoc homF categoryF _ _ _ _ Df Ef Rf).symm
    have hC : Cf ≫ (Df ≫ (Ef ≫ Rf)) = Kf ≫ Rf :=
      (congrArg (fun z => Cf ≫ z) hD).trans
        ((@Category.assoc homF categoryF _ _ _ _ Cf (Df ≫ Ef) Rf).symm)
    exact hJfRaw.trans
      (congrArg (fun z => (F.mapComp pf s₁).hom ≫ (Bf ≫ z)) hC)
  have hNf : F.map₂ Nf.hom = Jf.hom :=
    unitNaturalityIso_hom_map hF f
  have hFinal := Pseudofunctor.unitComposition_mapped_final_square
    F pf s₀ s₁ f g Nf Jf Bf Kf hNf hJf
  change y₂ ≫ y₃ ≫ m₃ ≫ m₄ ≫ m₅ =
    alphaF ≫ (Bf ▷ F.map g) ≫ (Kf ▷ F.map g) ≫
      alphaFinal ≫ finalComp ≫ Rfg at hFinal
  have hKg := Pseudofunctor.unitComposition_cancel_middle_comparison
    (F.map pf) κg (F.map s₂)
  change kgInvW ≫ alphaPg ≫ y₀ = alphaWg at hKg
  have hKf := Pseudofunctor.unitComposition_cancel_left_comparison
    κf Wg (F.map s₂) (F.map s₁) (F.map g) Kg
  change kfInvW ≫ alphaWg ≫ y₁ ≫ alphaF ≫
      (Bf ▷ F.map g) =
    (α_ Wf Wg (F.map s₂)).hom ≫
      (Wf ◁ Kg) ≫ alphaWf at hKf
  let rest₂ := m₃ ≫ (m₄ ≫ m₅)
  have hPrefixContext :
      m₀ ≫ (m₁ ≫ (m₂ ≫ rest₂)) =
        (Afg ≫ Bfg ≫ transportW ≫ omegaW ≫ kfInvW ≫ kgInvW ≫
          alphaPg ≫ x₀ ≫ x₁) ≫ (m₂ ≫ rest₂) := by
    have hGroup : m₀ ≫ (m₁ ≫ (m₂ ≫ rest₂)) =
        (m₀ ≫ m₁) ≫ (m₂ ≫ rest₂) :=
      (@Category.assoc targetHom targetCategory _ _ _ _
        m₀ m₁ (m₂ ≫ rest₂)).symm
    have hSubstitute :=
      congrArg (fun z => z ≫ (m₂ ≫ rest₂)) hPrefix
    exact hGroup.trans hSubstitute
  let prefixSecond :=
    Afg ≫ Bfg ≫ transportW ≫ omegaW ≫ kfInvW ≫ kgInvW ≫ alphaPg
  have hSecondContext :
      (Afg ≫ Bfg ≫ transportW ≫ omegaW ≫ kfInvW ≫ kgInvW ≫
          alphaPg ≫ x₀ ≫ x₁) ≫ (m₂ ≫ rest₂) =
        prefixSecond ≫
          ((y₀ ≫ y₁ ≫ y₂ ≫ y₃) ≫ rest₂) := by
    have pull {X Y Z W : targetHom}
        (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
        a ≫ (b ≫ c) = (a ≫ b) ≫ c :=
      (@Category.assoc targetHom targetCategory _ _ _ _ a b c).symm
    let tail := x₀ ≫ x₁
    let p₆ := kgInvW ≫ alphaPg
    let p₅ := kfInvW ≫ p₆
    let p₄ := omegaW ≫ p₅
    let p₃ := transportW ≫ p₄
    let p₂ := Bfg ≫ p₃
    let p₁ := Afg ≫ p₂
    have e₆ : kgInvW ≫ (alphaPg ≫ tail) = p₆ ≫ tail :=
      pull kgInvW alphaPg tail
    have e₅ : kfInvW ≫ (kgInvW ≫ (alphaPg ≫ tail)) = p₅ ≫ tail :=
      (congrArg (fun z => kfInvW ≫ z) e₆).trans
        (pull kfInvW p₆ tail)
    have e₄ : omegaW ≫ (kfInvW ≫ (kgInvW ≫ (alphaPg ≫ tail))) =
        p₄ ≫ tail :=
      (congrArg (fun z => omegaW ≫ z) e₅).trans
        (pull omegaW p₅ tail)
    have e₃ : transportW ≫
          (omegaW ≫ (kfInvW ≫ (kgInvW ≫ (alphaPg ≫ tail)))) =
        p₃ ≫ tail :=
      (congrArg (fun z => transportW ≫ z) e₄).trans
        (pull transportW p₄ tail)
    have e₂ : Bfg ≫
          (transportW ≫
            (omegaW ≫ (kfInvW ≫ (kgInvW ≫ (alphaPg ≫ tail))))) =
        p₂ ≫ tail :=
      (congrArg (fun z => Bfg ≫ z) e₃).trans
        (pull Bfg p₃ tail)
    have e₁ : Afg ≫
          (Bfg ≫
            (transportW ≫
              (omegaW ≫ (kfInvW ≫ (kgInvW ≫ (alphaPg ≫ tail)))))) =
        p₁ ≫ tail :=
      (congrArg (fun z => Afg ≫ z) e₂).trans
        (pull Afg p₂ tail)
    have hPrefixSplit :
        Afg ≫ Bfg ≫ transportW ≫ omegaW ≫ kfInvW ≫ kgInvW ≫
            alphaPg ≫ x₀ ≫ x₁ =
          prefixSecond ≫ (x₀ ≫ x₁) := by
      change Afg ≫
          (Bfg ≫
            (transportW ≫
              (omegaW ≫
                (kfInvW ≫ (kgInvW ≫ (alphaPg ≫ tail)))))) =
        p₁ ≫ tail
      exact e₁
    have hAttach :
        (Afg ≫ Bfg ≫ transportW ≫ omegaW ≫ kfInvW ≫ kgInvW ≫
            alphaPg ≫ x₀ ≫ x₁) ≫ (m₂ ≫ rest₂) =
          (prefixSecond ≫ (x₀ ≫ x₁)) ≫ (m₂ ≫ rest₂) :=
      congrArg (fun z => z ≫ (m₂ ≫ rest₂)) hPrefixSplit
    have hOuter :
        (prefixSecond ≫ (x₀ ≫ x₁)) ≫ (m₂ ≫ rest₂) =
          prefixSecond ≫ ((x₀ ≫ x₁) ≫ (m₂ ≫ rest₂)) :=
      @Category.assoc targetHom targetCategory _ _ _ _
        prefixSecond (x₀ ≫ x₁) (m₂ ≫ rest₂)
    have hSecondGroup :
        (x₀ ≫ x₁) ≫ (m₂ ≫ rest₂) =
          (x₀ ≫ (x₁ ≫ m₂)) ≫ rest₂ := by
      have h₀ : (x₀ ≫ x₁) ≫ (m₂ ≫ rest₂) =
          x₀ ≫ (x₁ ≫ (m₂ ≫ rest₂)) :=
        @Category.assoc targetHom targetCategory _ _ _ _
          x₀ x₁ (m₂ ≫ rest₂)
      have h₁ : x₀ ≫ (x₁ ≫ (m₂ ≫ rest₂)) =
          x₀ ≫ ((x₁ ≫ m₂) ≫ rest₂) :=
        congrArg (fun z => x₀ ≫ z) (pull x₁ m₂ rest₂)
      have h₂ : x₀ ≫ ((x₁ ≫ m₂) ≫ rest₂) =
          (x₀ ≫ (x₁ ≫ m₂)) ≫ rest₂ :=
        pull x₀ (x₁ ≫ m₂) rest₂
      exact h₀.trans (h₁.trans h₂)
    have hGrouped :
        prefixSecond ≫ ((x₀ ≫ x₁) ≫ (m₂ ≫ rest₂)) =
          prefixSecond ≫ ((x₀ ≫ (x₁ ≫ m₂)) ≫ rest₂) :=
      congrArg (fun z => prefixSecond ≫ z) hSecondGroup
    have hSubstitute :=
      congrArg (fun z => prefixSecond ≫ (z ≫ rest₂)) hSecond
    exact hAttach.trans
      (hOuter.trans (hGrouped.trans hSubstitute))
  let prefixKg := Afg ≫ Bfg ≫ transportW ≫ omegaW ≫ kfInvW
  let suffixKg := y₁ ≫ (y₂ ≫ (y₃ ≫ rest₂))
  have hKgContext :
      prefixSecond ≫ ((y₀ ≫ y₁ ≫ y₂ ≫ y₃) ≫ rest₂) =
        prefixKg ≫ (alphaWg ≫ suffixKg) := by
    have pull {X Y Z W : targetHom}
        (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
        a ≫ (b ≫ c) = (a ≫ b) ≫ c :=
      (@Category.assoc targetHom targetCategory _ _ _ _ a b c).symm
    let mid := kgInvW ≫ alphaPg
    let q₄ := omegaW ≫ kfInvW
    let q₃ := transportW ≫ q₄
    let q₂ := Bfg ≫ q₃
    let q₁ := Afg ≫ q₂
    have e₄ : omegaW ≫ (kfInvW ≫ mid) = q₄ ≫ mid :=
      pull omegaW kfInvW mid
    have e₃ : transportW ≫ (omegaW ≫ (kfInvW ≫ mid)) = q₃ ≫ mid :=
      (congrArg (fun z => transportW ≫ z) e₄).trans
        (pull transportW q₄ mid)
    have e₂ : Bfg ≫ (transportW ≫ (omegaW ≫ (kfInvW ≫ mid))) =
        q₂ ≫ mid :=
      (congrArg (fun z => Bfg ≫ z) e₃).trans
        (pull Bfg q₃ mid)
    have e₁ : Afg ≫
          (Bfg ≫ (transportW ≫ (omegaW ≫ (kfInvW ≫ mid)))) =
        q₁ ≫ mid :=
      (congrArg (fun z => Afg ≫ z) e₂).trans
        (pull Afg q₂ mid)
    have hPrefixSplit : prefixSecond = prefixKg ≫ mid := by
      change Afg ≫
          (Bfg ≫
            (transportW ≫
              (omegaW ≫ (kfInvW ≫ (kgInvW ≫ alphaPg))))) =
        q₁ ≫ mid
      exact e₁
    let fullSuffix := (y₀ ≫ y₁ ≫ y₂ ≫ y₃) ≫ rest₂
    have hPrefixContext : prefixSecond ≫ fullSuffix =
        (prefixKg ≫ mid) ≫ fullSuffix :=
      congrArg (fun z => z ≫ fullSuffix) hPrefixSplit
    have hOuter : (prefixKg ≫ mid) ≫ fullSuffix =
        prefixKg ≫ (mid ≫ fullSuffix) :=
      @Category.assoc targetHom targetCategory _ _ _ _
        prefixKg mid fullSuffix
    have hSuffixShape : fullSuffix = y₀ ≫ suffixKg := by
      change (y₀ ≫ (y₁ ≫ (y₂ ≫ y₃))) ≫ rest₂ =
        y₀ ≫ (y₁ ≫ (y₂ ≫ (y₃ ≫ rest₂)))
      have h₂ : (y₂ ≫ y₃) ≫ rest₂ = y₂ ≫ (y₃ ≫ rest₂) :=
        @Category.assoc targetHom targetCategory _ _ _ _ y₂ y₃ rest₂
      have h₁ : (y₁ ≫ (y₂ ≫ y₃)) ≫ rest₂ =
          y₁ ≫ (y₂ ≫ (y₃ ≫ rest₂)) :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          y₁ (y₂ ≫ y₃) rest₂).trans
          (congrArg (fun z => y₁ ≫ z) h₂)
      exact (@Category.assoc targetHom targetCategory _ _ _ _
        y₀ (y₁ ≫ (y₂ ≫ y₃)) rest₂).trans
          (congrArg (fun z => y₀ ≫ z) h₁)
    have hSuffixContext : prefixKg ≫ (mid ≫ fullSuffix) =
        prefixKg ≫ (mid ≫ (y₀ ≫ suffixKg)) :=
      congrArg (fun z => prefixKg ≫ (mid ≫ z)) hSuffixShape
    have hKgGroup : mid ≫ (y₀ ≫ suffixKg) =
        (kgInvW ≫ (alphaPg ≫ y₀)) ≫ suffixKg := by
      change (kgInvW ≫ alphaPg) ≫ (y₀ ≫ suffixKg) =
        (kgInvW ≫ (alphaPg ≫ y₀)) ≫ suffixKg
      have h₀ := @Category.assoc targetHom targetCategory _ _ _ _
        kgInvW alphaPg (y₀ ≫ suffixKg)
      have h₁ := congrArg (fun z => kgInvW ≫ z)
        (pull alphaPg y₀ suffixKg)
      have h₂ := pull kgInvW (alphaPg ≫ y₀) suffixKg
      exact h₀.trans (h₁.trans h₂)
    have hGrouped : prefixKg ≫ (mid ≫ (y₀ ≫ suffixKg)) =
        prefixKg ≫ ((kgInvW ≫ (alphaPg ≫ y₀)) ≫ suffixKg) :=
      congrArg (fun z => prefixKg ≫ z) hKgGroup
    have hSubstitute :=
      congrArg (fun z => prefixKg ≫ (z ≫ suffixKg)) hKg
    change prefixSecond ≫ fullSuffix = prefixKg ≫ (alphaWg ≫ suffixKg)
    exact hPrefixContext.trans
      (hOuter.trans
        (hSuffixContext.trans (hGrouped.trans hSubstitute)))
  let prefixFinal := prefixKg ≫ alphaWg ≫ y₁
  have hFinalContext :
      prefixKg ≫ (alphaWg ≫ suffixKg) =
        prefixFinal ≫
          (alphaF ≫ (Bf ▷ F.map g) ≫ (Kf ▷ F.map g) ≫
            alphaFinal ≫ finalComp ≫ Rfg) := by
    have pull {X Y Z W : targetHom}
        (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
        a ≫ (b ≫ c) = (a ≫ b) ≫ c :=
      (@Category.assoc targetHom targetCategory _ _ _ _ a b c).symm
    let finalSource := y₂ ≫ (y₃ ≫ rest₂)
    let finalTarget :=
      alphaF ≫ (Bf ▷ F.map g) ≫ (Kf ▷ F.map g) ≫
        alphaFinal ≫ finalComp ≫ Rfg
    have hSuffix : suffixKg = y₁ ≫ finalSource := rfl
    have hSuffixContext : prefixKg ≫ (alphaWg ≫ suffixKg) =
        prefixKg ≫ (alphaWg ≫ (y₁ ≫ finalSource)) :=
      congrArg (fun z => prefixKg ≫ (alphaWg ≫ z)) hSuffix
    have hAlphaGroup :
        prefixKg ≫ (alphaWg ≫ (y₁ ≫ finalSource)) =
          prefixKg ≫ ((alphaWg ≫ y₁) ≫ finalSource) :=
      congrArg (fun z => prefixKg ≫ z)
        (pull alphaWg y₁ finalSource)
    have hPrefixGroup :
        prefixKg ≫ ((alphaWg ≫ y₁) ≫ finalSource) =
          prefixFinal ≫ finalSource := by
      change prefixKg ≫ ((alphaWg ≫ y₁) ≫ finalSource) =
        (prefixKg ≫ (alphaWg ≫ y₁)) ≫ finalSource
      exact pull prefixKg (alphaWg ≫ y₁) finalSource
    have hFinalTyped : finalSource = finalTarget := by
      change y₂ ≫ y₃ ≫ m₃ ≫ m₄ ≫ m₅ =
        alphaF ≫ (Bf ▷ F.map g) ≫ (Kf ▷ F.map g) ≫
          alphaFinal ≫ finalComp ≫ Rfg
      exact hFinal
    have hSubstitute : prefixFinal ≫ finalSource =
        prefixFinal ≫ finalTarget :=
      congrArg (fun z => prefixFinal ≫ z) hFinalTyped
    change prefixKg ≫ (alphaWg ≫ suffixKg) =
      prefixFinal ≫ finalTarget
    exact hSuffixContext.trans
      (hAlphaGroup.trans (hPrefixGroup.trans hSubstitute))
  let suffixKf := (Kf ▷ F.map g) ≫ (alphaFinal ≫ (finalComp ≫ Rfg))
  have hKfContext :
      prefixFinal ≫
          (alphaF ≫ (Bf ▷ F.map g) ≫ (Kf ▷ F.map g) ≫
            alphaFinal ≫ finalComp ≫ Rfg) =
        (Afg ≫ Bfg ≫ transportW ≫ omegaW) ≫
          ((α_ Wf Wg (F.map s₂)).hom ≫
            (Wf ◁ Kg) ≫ alphaWf ≫ suffixKf) := by
    have pull {X Y Z W : targetHom}
        (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
        a ≫ (b ≫ c) = (a ≫ b) ≫ c :=
      (@Category.assoc targetHom targetCategory _ _ _ _ a b c).symm
    let head₃ := transportW ≫ omegaW
    let head₂ := Bfg ≫ head₃
    let head := Afg ≫ head₂
    have e₃ : transportW ≫ (omegaW ≫ kfInvW) = head₃ ≫ kfInvW :=
      pull transportW omegaW kfInvW
    have e₂ : Bfg ≫ (transportW ≫ (omegaW ≫ kfInvW)) =
        head₂ ≫ kfInvW :=
      (congrArg (fun z => Bfg ≫ z) e₃).trans
        (pull Bfg head₃ kfInvW)
    have e₁ : Afg ≫ (Bfg ≫ (transportW ≫ (omegaW ≫ kfInvW))) =
        head ≫ kfInvW :=
      (congrArg (fun z => Afg ≫ z) e₂).trans
        (pull Afg head₂ kfInvW)
    have hPrefixKgSplit : prefixKg = head ≫ kfInvW := by
      change Afg ≫
          (Bfg ≫ (transportW ≫ (omegaW ≫ kfInvW))) =
        head ≫ kfInvW
      exact e₁
    let lead := kfInvW ≫ (alphaWg ≫ y₁)
    have hPrefixFinalSplit : prefixFinal = head ≫ lead := by
      have hReplace : prefixKg ≫ (alphaWg ≫ y₁) =
          (head ≫ kfInvW) ≫ (alphaWg ≫ y₁) :=
        congrArg (fun z => z ≫ (alphaWg ≫ y₁)) hPrefixKgSplit
      have hGroup : (head ≫ kfInvW) ≫ (alphaWg ≫ y₁) =
          head ≫ lead :=
        @Category.assoc targetHom targetCategory _ _ _ _
          head kfInvW (alphaWg ≫ y₁)
      change prefixKg ≫ (alphaWg ≫ y₁) = head ≫ lead
      exact hReplace.trans hGroup
    let BfW := Bf ▷ F.map g
    let finalTarget := alphaF ≫ (BfW ≫ suffixKf)
    let kSource :=
      kfInvW ≫ (alphaWg ≫ (y₁ ≫ (alphaF ≫ BfW)))
    have hFinalShape :
        alphaF ≫ (Bf ▷ F.map g) ≫ (Kf ▷ F.map g) ≫
            alphaFinal ≫ finalComp ≫ Rfg = finalTarget := rfl
    have hLeadGroup : lead ≫ finalTarget = kSource ≫ suffixKf := by
      change (kfInvW ≫ (alphaWg ≫ y₁)) ≫
          (alphaF ≫ (BfW ≫ suffixKf)) =
        (kfInvW ≫ (alphaWg ≫ (y₁ ≫ (alphaF ≫ BfW)))) ≫ suffixKf
      have h₀ := @Category.assoc targetHom targetCategory _ _ _ _
        kfInvW (alphaWg ≫ y₁) (alphaF ≫ (BfW ≫ suffixKf))
      have h₁ := congrArg (fun z => kfInvW ≫ z)
        (@Category.assoc targetHom targetCategory _ _ _ _
          alphaWg y₁ (alphaF ≫ (BfW ≫ suffixKf)))
      have h₃ := congrArg
        (fun z => kfInvW ≫ (alphaWg ≫ (y₁ ≫ z)))
        (pull alphaF BfW suffixKf)
      have h₄ := congrArg (fun z => kfInvW ≫ (alphaWg ≫ z))
        (pull y₁ (alphaF ≫ BfW) suffixKf)
      have h₅ := congrArg (fun z => kfInvW ≫ z)
        (pull alphaWg (y₁ ≫ (alphaF ≫ BfW)) suffixKf)
      have h₆ := pull kfInvW
        (alphaWg ≫ (y₁ ≫ (alphaF ≫ BfW))) suffixKf
      exact h₀.trans
        (h₁.trans (h₃.trans (h₄.trans (h₅.trans h₆))))
    have hPrefixContext : prefixFinal ≫ finalTarget =
        (head ≫ lead) ≫ finalTarget :=
      congrArg (fun z => z ≫ finalTarget) hPrefixFinalSplit
    have hOuter : (head ≫ lead) ≫ finalTarget =
        head ≫ (lead ≫ finalTarget) :=
      @Category.assoc targetHom targetCategory _ _ _ _
        head lead finalTarget
    have hGrouped : head ≫ (lead ≫ finalTarget) =
        head ≫ (kSource ≫ suffixKf) :=
      congrArg (fun z => head ≫ z) hLeadGroup
    have hSubstitute :=
      congrArg (fun z => head ≫ (z ≫ suffixKf)) hKf
    let kTarget :=
      (α_ Wf Wg (F.map s₂)).hom ≫ ((Wf ◁ Kg) ≫ alphaWf)
    have hTargetGroup : head ≫ (kTarget ≫ suffixKf) =
        head ≫
          ((α_ Wf Wg (F.map s₂)).hom ≫
            ((Wf ◁ Kg) ≫ (alphaWf ≫ suffixKf))) := by
      have hInner :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          (α_ Wf Wg (F.map s₂)).hom ((Wf ◁ Kg) ≫ alphaWf) suffixKf).trans
          (congrArg (fun z => (α_ Wf Wg (F.map s₂)).hom ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              (Wf ◁ Kg) alphaWf suffixKf))
      exact congrArg (fun z => head ≫ z) hInner
    change prefixFinal ≫ finalTarget =
      head ≫
        ((α_ Wf Wg (F.map s₂)).hom ≫
          ((Wf ◁ Kg) ≫ (alphaWf ≫ suffixKf)))
    exact hPrefixContext.trans
      (hOuter.trans (hGrouped.trans (hSubstitute.trans hTargetGroup)))
  have hFold :
      ((α_ Wf Wg (F.map s₂)).hom ≫
          (Wf ◁ Kg) ≫ alphaWf ≫ suffixKf) =
        Bicategory.leftAdjointSquare.vcomp Kf Kg ≫
          finalComp ≫ Rfg := by
    have pull {X Y Z W : targetHom}
        (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
        a ≫ (b ≫ c) = (a ≫ b) ≫ c :=
      (@Category.assoc targetHom targetCategory _ _ _ _ a b c).symm
    let a₀ := (α_ Wf Wg (F.map s₂)).hom
    let a₁ := Wf ◁ Kg
    let a₂ := alphaWf
    let a₃ := Kf ▷ F.map g
    let a₄ := alphaFinal
    let tail := finalComp ≫ Rfg
    let q₄ := a₃ ≫ a₄
    let q₃ := a₂ ≫ q₄
    let q₂ := a₁ ≫ q₃
    let q₁ := a₀ ≫ q₂
    have e₄ : a₃ ≫ (a₄ ≫ tail) = q₄ ≫ tail :=
      pull a₃ a₄ tail
    have e₃ : a₂ ≫ (a₃ ≫ (a₄ ≫ tail)) = q₃ ≫ tail :=
      (congrArg (fun z => a₂ ≫ z) e₄).trans
        (pull a₂ q₄ tail)
    have e₂ : a₁ ≫ (a₂ ≫ (a₃ ≫ (a₄ ≫ tail))) = q₂ ≫ tail :=
      (congrArg (fun z => a₁ ≫ z) e₃).trans
        (pull a₁ q₃ tail)
    have e₁ : a₀ ≫ (a₁ ≫ (a₂ ≫ (a₃ ≫ (a₄ ≫ tail)))) =
        q₁ ≫ tail :=
      (congrArg (fun z => a₀ ≫ z) e₂).trans
        (pull a₀ q₂ tail)
    have hVcomp : q₁ = Bicategory.leftAdjointSquare.vcomp Kf Kg := rfl
    change a₀ ≫ (a₁ ≫ (a₂ ≫ (a₃ ≫ (a₄ ≫ tail)))) =
      Bicategory.leftAdjointSquare.vcomp Kf Kg ≫ tail
    exact e₁.trans (congrArg (fun z => z ≫ tail) hVcomp)
  have hFoldContext :
      (Afg ≫ Bfg ≫ transportW ≫ omegaW) ≫
          ((α_ Wf Wg (F.map s₂)).hom ≫
            (Wf ◁ Kg) ≫ alphaWf ≫ suffixKf) =
        Afg ≫ Bfg ≫ transportW ≫
          ((omegaW ≫ Bicategory.leftAdjointSquare.vcomp Kf Kg) ≫
            finalComp ≫ Rfg) := by
    have pull {X Y Z W : targetHom}
        (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
        a ≫ (b ≫ c) = (a ≫ b) ≫ c :=
      (@Category.assoc targetHom targetCategory _ _ _ _ a b c).symm
    let head₂ := Bfg ≫ transportW
    let head := Afg ≫ head₂
    let capPrefix := Afg ≫ (Bfg ≫ (transportW ≫ omegaW))
    let vcomp := Bicategory.leftAdjointSquare.vcomp Kf Kg
    let tail := finalComp ≫ Rfg
    let folded := vcomp ≫ tail
    have hPrefixSplit : capPrefix = head ≫ omegaW := by
      have e₂ : Bfg ≫ (transportW ≫ omegaW) = head₂ ≫ omegaW :=
        pull Bfg transportW omegaW
      have e₁ : Afg ≫ (Bfg ≫ (transportW ≫ omegaW)) =
          head ≫ omegaW :=
        (congrArg (fun z => Afg ≫ z) e₂).trans
          (pull Afg head₂ omegaW)
      exact e₁
    have hFoldTyped :
        (α_ Wf Wg (F.map s₂)).hom ≫
            (Wf ◁ Kg) ≫ alphaWf ≫ suffixKf = folded := by
      change (α_ Wf Wg (F.map s₂)).hom ≫
          (Wf ◁ Kg) ≫ alphaWf ≫ suffixKf =
        vcomp ≫ finalComp ≫ Rfg
      exact hFold
    have hSubstitute : capPrefix ≫
          ((α_ Wf Wg (F.map s₂)).hom ≫
            (Wf ◁ Kg) ≫ alphaWf ≫ suffixKf) =
        capPrefix ≫ folded :=
      congrArg (fun z => capPrefix ≫ z) hFoldTyped
    have hPrefixContext : capPrefix ≫ folded =
        (head ≫ omegaW) ≫ folded :=
      congrArg (fun z => z ≫ folded) hPrefixSplit
    have hOuter : (head ≫ omegaW) ≫ folded =
        head ≫ (omegaW ≫ folded) :=
      @Category.assoc targetHom targetCategory _ _ _ _
        head omegaW folded
    have hOmega : omegaW ≫ folded =
        (omegaW ≫ vcomp) ≫ tail := by
      change omegaW ≫ (vcomp ≫ tail) = (omegaW ≫ vcomp) ≫ tail
      exact pull omegaW vcomp tail
    have hOmegaContext : head ≫ (omegaW ≫ folded) =
        head ≫ ((omegaW ≫ vcomp) ≫ tail) :=
      congrArg (fun z => head ≫ z) hOmega
    have hHeadExpand : head ≫ ((omegaW ≫ vcomp) ≫ tail) =
        Afg ≫ (Bfg ≫ (transportW ≫ ((omegaW ≫ vcomp) ≫ tail))) := by
      have h₀ := @Category.assoc targetHom targetCategory _ _ _ _
        Afg head₂ ((omegaW ≫ vcomp) ≫ tail)
      have h₁ := congrArg (fun z => Afg ≫ z)
        (@Category.assoc targetHom targetCategory _ _ _ _
          Bfg transportW ((omegaW ≫ vcomp) ≫ tail))
      exact h₀.trans h₁
    change capPrefix ≫
        ((α_ Wf Wg (F.map s₂)).hom ≫
          (Wf ◁ Kg) ≫ alphaWf ≫ suffixKf) =
      Afg ≫ (Bfg ≫
        (transportW ≫ ((omegaW ≫ vcomp) ≫ tail)))
    exact hSubstitute.trans
      (hPrefixContext.trans
        (hOuter.trans (hOmegaContext.trans hHeadExpand)))
  exact hExpose.trans
    (hPrefixContext.trans
      (hSecondContext.trans
        (hKgContext.trans
          (hFinalContext.trans (hKfContext.trans hFoldContext)))))

/-- The actual native composition equation after applying F. The proof keeps
the original compositor comparison until the image-family naturality theorem
cancels its genuine hom/inverse pair. -/
theorem unitNaturalityIso_comp_image
    (hF : F.IsBiequivalence) {b₀ b₁ b₂ : B}
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    let G := inversePseudofunctor hF
    let P := F.comp G
    let I := Pseudofunctor.id B
    let s₀ := (unitPointEquivalence hF b₀).hom
    let s₁ := (unitPointEquivalence hF b₁).hom
    let s₂ := (unitPointEquivalence hF b₂).hom
    let Nf := unitNaturalityIso hF f
    let Ng := unitNaturalityIso hF g
    let Nfg := unitNaturalityIso hF (f ≫ g)
    let nativeWord :=
      ((P.mapComp f g).hom ▷ s₂) ≫
        (α_ (P.map f) (P.map g) s₂).hom ≫
        (P.map f ◁ Ng.hom) ≫
        (α_ (P.map f) s₁ (I.map g)).inv ≫
        (Nf.hom ▷ I.map g) ≫
        (α_ s₀ (I.map f) (I.map g)).hom
    F.map₂ (Nfg.hom ≫ (s₀ ◁ (I.mapComp f g).hom)) =
      F.map₂ nativeWord := by
  let G := inversePseudofunctor hF
  let P := F.comp G
  let I := Pseudofunctor.id B
  let pf := G.map (F.map f)
  let pg := G.map (F.map g)
  let pfg := G.map (F.map (f ≫ g))
  let s₀ := (unitPointEquivalence hF b₀).hom
  let s₁ := (unitPointEquivalence hF b₁).hom
  let s₂ := (unitPointEquivalence hF b₂).hom
  let Nf := unitNaturalityIso hF f
  let Ng := unitNaturalityIso hF g
  let Nfg := unitNaturalityIso hF (f ≫ g)
  let Jfg := unitNaturalityImageIso hF (f ≫ g)
  let e₀ := (objObjPreimageEquivalence hF (F.obj b₀)).toSpecified
  let e₁ := (objObjPreimageEquivalence hF (F.obj b₁)).toSpecified
  let e₂ := (objObjPreimageEquivalence hF (F.obj b₂)).toSpecified
  let ef₀ := unitPointHomImageIso hF b₀
  let ef₁ := unitPointHomImageIso hF b₁
  let ef₂ := unitPointHomImageIso hF b₂
  let xi := F.mapComp f g
  let Wfg := (homTransport hF (F.obj b₀) (F.obj b₂)).obj (F.map (f ≫ g))
  let Kf :=
    (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
      e₀ e₁ ef₀ ef₁ (F.map f)).hom
  let Kg :=
    (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
      e₁ e₂ ef₁ ef₂ (F.map g)).hom
  let Kfg :=
    (Bicategory.SpecifiedEquivalence.imageTransportCounitIso
      e₀ e₂ ef₀ ef₂ (F.map (f ≫ g))).hom
  let Afg := (F.mapComp pfg s₂).hom
  let Bfg := (inversePrelaxMapIso hF (F.map (f ≫ g))).hom ▷ F.map s₂
  let transportW :=
    ((homTransport hF (F.obj b₀) (F.obj b₂)).map xi.hom) ▷ F.map s₂
  let omegaW :=
    (homTransportMapCompIso hF (F.map f) (F.map g)).hom ▷ F.map s₂
  let paste := Bicategory.leftAdjointSquare.vcomp Kf Kg
  let finalComp := F.map s₀ ◁ xi.inv
  let Rfg := (F.mapComp s₀ (f ≫ g)).inv
  let nativeWord :=
    (((F.comp G).mapComp f g).hom ▷ s₂) ≫
      (α_ pf pg s₂).hom ≫
      (pf ◁ Ng.hom) ≫
      (α_ pf s₁ g).inv ≫
      (Nf.hom ▷ g) ≫
      (α_ s₀ f g).hom
  let targetHom : Type v₂ := F.obj (G.obj (F.obj b₀)) ⟶ F.obj b₂
  let targetCategory : Category.{w₂} targetHom := inferInstance
  have hNative := unitComposition_mapped_native_rhs hF f g
  change F.map₂ nativeWord =
    Afg ≫ Bfg ≫ transportW ≫
      ((omegaW ≫ paste) ≫ finalComp ≫ Rfg) at hNative
  have hKComp :=
    Bicategory.SpecifiedEquivalence.imageTransportCounit_comp_of_iso
      e₀ e₁ e₂ ef₀ ef₁ ef₂ (F.map f) (F.map g) xi
  change transportW ≫ (omegaW ≫ (paste ≫ finalComp)) = Kfg at hKComp
  have hCore :
      transportW ≫ ((omegaW ≫ paste) ≫ finalComp) = Kfg := by
    have hAssoc :
        transportW ≫ ((omegaW ≫ paste) ≫ finalComp) =
          transportW ≫ (omegaW ≫ (paste ≫ finalComp)) :=
      congrArg (fun z => transportW ≫ z)
        (@Category.assoc targetHom targetCategory _ _ _ _
          omegaW paste finalComp)
    exact hAssoc.trans hKComp
  have hCoreContext :
      Afg ≫ Bfg ≫ transportW ≫
          ((omegaW ≫ paste) ≫ finalComp ≫ Rfg) =
        Afg ≫ Bfg ≫ Kfg ≫ Rfg := by
    have hGroup :
        transportW ≫ ((omegaW ≫ paste) ≫ (finalComp ≫ Rfg)) =
          (transportW ≫ ((omegaW ≫ paste) ≫ finalComp)) ≫ Rfg := by
      have hTail :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          (omegaW ≫ paste) finalComp Rfg).symm
      exact (congrArg (fun z => transportW ≫ z) hTail).trans
        (@Category.assoc targetHom targetCategory _ _ _ _
          transportW ((omegaW ≫ paste) ≫ finalComp) Rfg).symm
    have hGroupContext :=
      congrArg (fun z => Afg ≫ (Bfg ≫ z)) hGroup
    have hSubstitute :=
      congrArg (fun z => Afg ≫ (Bfg ≫ (z ≫ Rfg))) hCore
    exact hGroupContext.trans hSubstitute
  have hJRaw := unitNaturalityImageIso_hom hF (f ≫ g)
  change Jfg.hom =
    Afg ≫ Bfg ≫
      (Wfg ◁ ef₂.hom) ≫
      (Bicategory.SpecifiedEquivalence.transportCounitIso
        e₀ e₂ (F.map (f ≫ g))).hom ≫
      (ef₀.inv ▷ F.map (f ≫ g)) ≫ Rfg at hJRaw
  have hJfg : Jfg.hom = Afg ≫ Bfg ≫ Kfg ≫ Rfg := by
    let Cfg := Wfg ◁ ef₂.hom
    let Dfg := (Bicategory.SpecifiedEquivalence.transportCounitIso
      e₀ e₂ (F.map (f ≫ g))).hom
    let Efg := ef₀.inv ▷ F.map (f ≫ g)
    have hInner : Cfg ≫ (Dfg ≫ (Efg ≫ Rfg)) =
        (Cfg ≫ (Dfg ≫ Efg)) ≫ Rfg := by
      have hD :=
        (@Category.assoc targetHom targetCategory _ _ _ _ Dfg Efg Rfg).symm
      exact (congrArg (fun z => Cfg ≫ z) hD).trans
        (@Category.assoc targetHom targetCategory _ _ _ _
          Cfg (Dfg ≫ Efg) Rfg).symm
    have hKfg : Kfg = Cfg ≫ (Dfg ≫ Efg) := rfl
    have hShape : Cfg ≫ (Dfg ≫ (Efg ≫ Rfg)) = Kfg ≫ Rfg :=
      hInner.trans (congrArg (fun z => z ≫ Rfg) hKfg.symm)
    have hContext :=
      congrArg (fun z => Afg ≫ (Bfg ≫ z)) hShape
    exact hJRaw.trans hContext
  have hRightFold : F.map₂ nativeWord = Jfg.hom :=
    hNative.trans (hCoreContext.trans hJfg.symm)
  have hNfg : F.map₂ Nfg.hom = Jfg.hom :=
    unitNaturalityIso_hom_map hF (f ≫ g)
  have hICap : (I.mapComp f g).hom = 𝟙 (f ≫ g) := rfl
  have hMappedCap :
      F.map₂ (s₀ ◁ (I.mapComp f g).hom) =
        𝟙 (F.map (s₀ ≫ (f ≫ g))) := by
    have hSourceCap : s₀ ◁ (I.mapComp f g).hom =
        𝟙 (s₀ ≫ (f ≫ g)) :=
      (congrArg (fun z => s₀ ◁ z) hICap).trans
        (Bicategory.whiskerLeft_id s₀ (f ≫ g))
    exact (congrArg (fun eta => F.map₂ eta) hSourceCap).trans
      (F.toPrelaxFunctor.map₂_id (s₀ ≫ (f ≫ g)))
  have hLeftComp := F.toPrelaxFunctor.map₂_comp
    Nfg.hom (s₀ ◁ (I.mapComp f g).hom)
  have hLeftFold :
      F.map₂ (Nfg.hom ≫ (s₀ ◁ (I.mapComp f g).hom)) = Jfg.hom := by
    have hNContext := congrArg
      (fun z => z ≫ F.map₂ (s₀ ◁ (I.mapComp f g).hom)) hNfg
    have hCapContext := congrArg (fun z => Jfg.hom ≫ z) hMappedCap
    exact hLeftComp.trans
      (hNContext.trans
        (hCapContext.trans (Category.comp_id Jfg.hom)))
  change F.map₂ (Nfg.hom ≫ (s₀ ◁ (I.mapComp f g).hom)) =
    F.map₂ nativeWord
  exact hLeftFold.trans hRightFold.symm

/-- Literal StrongTrans composition compatibility of the chosen unit. -/
theorem unitNaturalityIso_comp
    (hF : F.IsBiequivalence) {b₀ b₁ b₂ : B}
    (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    let G := inversePseudofunctor hF
    let P := F.comp G
    let I := Pseudofunctor.id B
    let s₀ := (unitPointEquivalence hF b₀).hom
    let s₁ := (unitPointEquivalence hF b₁).hom
    let s₂ := (unitPointEquivalence hF b₂).hom
    let Nf := unitNaturalityIso hF f
    let Ng := unitNaturalityIso hF g
    let Nfg := unitNaturalityIso hF (f ≫ g)
    Nfg.hom ≫ (s₀ ◁ (I.mapComp f g).hom) =
      ((P.mapComp f g).hom ▷ s₂) ≫
        (α_ (P.map f) (P.map g) s₂).hom ≫
        (P.map f ◁ Ng.hom) ≫
        (α_ (P.map f) s₁ (I.map g)).inv ≫
        (Nf.hom ▷ I.map g) ≫
        (α_ s₀ (I.map f) (I.map g)).hom := by
  let G := inversePseudofunctor hF
  let P := F.comp G
  let I := Pseudofunctor.id B
  let s₀ := (unitPointEquivalence hF b₀).hom
  let s₁ := (unitPointEquivalence hF b₁).hom
  let s₂ := (unitPointEquivalence hF b₂).hom
  let Nf := unitNaturalityIso hF f
  let Ng := unitNaturalityIso hF g
  let Nfg := unitNaturalityIso hF (f ≫ g)
  let nativeWord :=
    ((P.mapComp f g).hom ▷ s₂) ≫
      (α_ (P.map f) (P.map g) s₂).hom ≫
      (P.map f ◁ Ng.hom) ≫
      (α_ (P.map f) s₁ (I.map g)).inv ≫
      (Nf.hom ▷ I.map g) ≫
      (α_ s₀ (I.map f) (I.map g)).hom
  let sourceObj := G.obj (F.obj b₀)
  let H := F.toPrelaxFunctor.mapFunctor sourceObj b₂
  let _ : H.IsEquivalence := hF.mapFunctor_isEquivalence sourceObj b₂
  let FF := Functor.FullyFaithful.ofFullyFaithful H
  have hMapped := unitNaturalityIso_comp_image hF f g
  change Nfg.hom ≫ (s₀ ◁ (I.mapComp f g).hom) = nativeWord
  apply FF.map_injective
  change F.map₂ (Nfg.hom ≫ (s₀ ◁ (I.mapComp f g).hom)) =
    F.map₂ nativeWord
  exact hMapped

end CategoryTheory.Pseudofunctor.IsBiequivalence
