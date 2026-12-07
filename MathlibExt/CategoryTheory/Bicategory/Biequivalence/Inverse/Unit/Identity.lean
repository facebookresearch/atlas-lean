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

import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Identity compatibility of the chosen inverse unit

The target-equivalence triangle and the actual pseudofunctor identity caps
prove the mapped identity equation, which local full faithfulness reflects to
the source comparison.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.SpecifiedEquivalence

open Category Bicategory

universe w v u

variable {C₀ : Type u} [Bicategory.{w, v} C₀]

/-- The target-side transport identity used by the mapped unit-comparison
identity law. No source reflected equivalence data is involved. -/
private theorem transportCounit_identity_core
    {X Y : C₀} (E : X ≌ Y) {q : Y ⟶ Y} (m : q ⟶ 𝟙 Y) :
    (transportCounitIso E.toSpecified E.toSpecified q).hom ≫
        (E.hom ◁ m) ≫ (ρ_ E.hom).hom =
      ((E.hom ◁ (m ▷ E.inv)) ▷ E.hom) ≫
        (((E.hom ◁ (λ_ E.inv).hom) ≫ E.unit.inv) ▷ E.hom) ≫
        (λ_ E.hom).hom := by
  let es := E.toSpecified
  let Jq := transportCounitIso es es q
  let Jid := transportCounitIso es es (𝟙 Y)
  let transportMap := E.hom ◁ (m ▷ E.inv)
  let transportId := (E.hom ◁ (λ_ E.inv).hom) ≫ E.unit.inv
  let targetHom : Type v := X ⟶ Y
  let targetCategory : Category.{w} targetHom := inferInstance
  have hNat := transportCounitIso_naturality es es m
  change (transportMap ▷ E.hom) ≫ Jid.hom =
    Jq.hom ≫ (E.hom ◁ m) at hNat
  let j1 := (α_ E.hom ((𝟙 Y) ≫ E.inv) E.hom).hom
  let j2 := E.hom ◁ (α_ (𝟙 Y) E.inv E.hom).hom
  let j3 := E.hom ◁ ((𝟙 Y) ◁ E.counit.hom)
  let j4 := E.hom ◁ (ρ_ (𝟙 Y)).hom
  let t1 := E.hom ◁ (λ_ E.inv).hom
  let t2 := E.unit.inv
  have hJid : Jid.hom = j1 ≫ j2 ≫ j3 ≫ j4 := by
    have h := transportCounitIso_hom es es (𝟙 Y)
    change Jid.hom = j1 ≫ j2 ≫ j3 ≫ j4 at h
    exact h
  have hTransportId :
      transportId ▷ E.hom =
        (t1 ▷ E.hom) ≫ (t2 ▷ E.hom) := by
    dsimp only [transportId, t1, t2]
    exact Bicategory.comp_whiskerRight
      (E.hom ◁ (λ_ E.inv).hom) E.unit.inv E.hom
  have hBaseExpanded :
      (j1 ≫ j2 ≫ j3 ≫ j4) ≫ (ρ_ E.hom).hom =
        (t1 ▷ E.hom) ≫ (t2 ▷ E.hom) ≫ (λ_ E.hom).hom := by
    have hTriangle := Bicategory.Equivalence.left_triangle_hom E
    dsimp only [j1, j2, j3, j4, t1, t2]
    bicat_normalize using hTriangle
  have hBase :
      Jid.hom ≫ (ρ_ E.hom).hom =
        (transportId ▷ E.hom) ≫ (λ_ E.hom).hom := by
    have hJContext : Jid.hom ≫ (ρ_ E.hom).hom =
        (j1 ≫ j2 ≫ j3 ≫ j4) ≫ (ρ_ E.hom).hom :=
      congrArg (fun z => z ≫ (ρ_ E.hom).hom) hJid
    have hGroup : (t1 ▷ E.hom) ≫ (t2 ▷ E.hom) ≫ (λ_ E.hom).hom =
        ((t1 ▷ E.hom) ≫ (t2 ▷ E.hom)) ≫ (λ_ E.hom).hom :=
      (@Category.assoc targetHom targetCategory _ _ _ _
        (t1 ▷ E.hom) (t2 ▷ E.hom) (λ_ E.hom).hom).symm
    have hTransportContext : ((t1 ▷ E.hom) ≫ (t2 ▷ E.hom)) ≫
        (λ_ E.hom).hom = (transportId ▷ E.hom) ≫ (λ_ E.hom).hom :=
      congrArg (fun z => z ≫ (λ_ E.hom).hom) hTransportId.symm
    exact hJContext.trans
      (hBaseExpanded.trans (hGroup.trans hTransportContext))
  change Jq.hom ≫ (E.hom ◁ m) ≫ (ρ_ E.hom).hom =
    (transportMap ▷ E.hom) ≫
      (transportId ▷ E.hom) ≫ (λ_ E.hom).hom
  have hGroupSource : Jq.hom ≫ (E.hom ◁ m) ≫ (ρ_ E.hom).hom =
      (Jq.hom ≫ (E.hom ◁ m)) ≫ (ρ_ E.hom).hom :=
    (@Category.assoc targetHom targetCategory _ _ _ _
      Jq.hom (E.hom ◁ m) (ρ_ E.hom).hom).symm
  have hNaturalityContext : (Jq.hom ≫ (E.hom ◁ m)) ≫ (ρ_ E.hom).hom =
      ((transportMap ▷ E.hom) ≫ Jid.hom) ≫ (ρ_ E.hom).hom :=
    congrArg (fun z => z ≫ (ρ_ E.hom).hom) hNat.symm
  have hGroupBase : ((transportMap ▷ E.hom) ≫ Jid.hom) ≫ (ρ_ E.hom).hom =
      (transportMap ▷ E.hom) ≫ (Jid.hom ≫ (ρ_ E.hom).hom) :=
    @Category.assoc targetHom targetCategory _ _ _ _
      (transportMap ▷ E.hom) Jid.hom (ρ_ E.hom).hom
  have hBaseContext : (transportMap ▷ E.hom) ≫ (Jid.hom ≫ (ρ_ E.hom).hom) =
      (transportMap ▷ E.hom) ≫ ((transportId ▷ E.hom) ≫ (λ_ E.hom).hom) :=
    congrArg (fun z => (transportMap ▷ E.hom) ≫ z) hBase
  exact hGroupSource.trans
    (hNaturalityContext.trans (hGroupBase.trans hBaseContext))


/-- Changing the image representative along i transports the target identity
core without changing its actual unit or counit data. -/
private theorem transportCounit_identity_image_dressing
    {X Y : C₀} (E : X ≌ Y) {q : Y ⟶ Y} (m : q ⟶ 𝟙 Y)
    {l : X ⟶ Y} (i : l ≅ E.hom) :
    let W := E.hom ≫ (q ≫ E.inv)
    let transportMap := E.hom ◁ (m ▷ E.inv)
    let transportId := (E.hom ◁ (λ_ E.inv).hom) ≫ E.unit.inv
    (W ◁ i.hom) ≫
        (transportCounitIso E.toSpecified E.toSpecified q).hom ≫
        (i.inv ▷ q) ≫ (l ◁ m) ≫ (ρ_ l).hom =
      (transportMap ▷ l) ≫
        (transportId ▷ l) ≫ (λ_ l).hom := by
  let W := E.hom ≫ (q ≫ E.inv)
  let T := E.hom ≫ ((𝟙 Y) ≫ E.inv)
  let J := transportCounitIso E.toSpecified E.toSpecified q
  let transportMap := E.hom ◁ (m ▷ E.inv)
  let transportId := (E.hom ◁ (λ_ E.inv).hom) ≫ E.unit.inv
  let leftCore :=
    J.hom ≫ (E.hom ◁ m) ≫ (ρ_ E.hom).hom
  let rightCore :=
    (transportMap ▷ E.hom) ≫
      (transportId ▷ E.hom) ≫ (λ_ E.hom).hom
  let targetHom : Type v := X ⟶ Y
  let targetCategory : Category.{w} targetHom := inferInstance
  have hCore : leftCore = rightCore := by
    exact transportCounit_identity_core E m
  have hExchangeLeft :
      (i.inv ▷ q) ≫ (l ◁ m) =
        (E.hom ◁ m) ≫ (i.inv ▷ 𝟙 Y) :=
    (Bicategory.whisker_exchange i.inv m).symm
  have hRho :
      (i.inv ▷ 𝟙 Y) ≫ (ρ_ l).hom =
        (ρ_ E.hom).hom ≫ i.inv :=
    Bicategory.rightUnitor_naturality i.inv
  have hExchangeMap :
      (W ◁ i.hom) ≫ (transportMap ▷ E.hom) =
        (transportMap ▷ l) ≫ (T ◁ i.hom) :=
    Bicategory.whisker_exchange transportMap i.hom
  have hExchangeId :
      (T ◁ i.hom) ≫ (transportId ▷ E.hom) =
        (transportId ▷ l) ≫ (𝟙 X ◁ i.hom) :=
    Bicategory.whisker_exchange transportId i.hom
  have hLambda :
      (𝟙 X ◁ i.hom) ≫ (λ_ E.hom).hom =
        (λ_ l).hom ≫ i.hom :=
    Bicategory.leftUnitor_naturality i.hom
  have hLeftFactor :
      (W ◁ i.hom) ≫ J.hom ≫
          (i.inv ▷ q) ≫ (l ◁ m) ≫ (ρ_ l).hom =
        (W ◁ i.hom) ≫ leftCore ≫ i.inv := by
    have hTail :
        (i.inv ▷ q) ≫ ((l ◁ m) ≫ (ρ_ l).hom) =
          (E.hom ◁ m) ≫ ((ρ_ E.hom).hom ≫ i.inv) := by
      calc
        (i.inv ▷ q) ≫ ((l ◁ m) ≫ (ρ_ l).hom) =
            ((i.inv ▷ q) ≫ (l ◁ m)) ≫ (ρ_ l).hom :=
          (@Category.assoc targetHom targetCategory _ _ _ _
            (i.inv ▷ q) (l ◁ m) (ρ_ l).hom).symm
        _ = ((E.hom ◁ m) ≫ (i.inv ▷ 𝟙 Y)) ≫ (ρ_ l).hom :=
          congrArg (fun z => z ≫ (ρ_ l).hom) hExchangeLeft
        _ = (E.hom ◁ m) ≫ ((i.inv ▷ 𝟙 Y) ≫ (ρ_ l).hom) :=
          @Category.assoc targetHom targetCategory _ _ _ _
            (E.hom ◁ m) (i.inv ▷ 𝟙 Y) (ρ_ l).hom
        _ = (E.hom ◁ m) ≫ ((ρ_ E.hom).hom ≫ i.inv) :=
          congrArg (fun z => (E.hom ◁ m) ≫ z) hRho
    have hTailContext :
        (W ◁ i.hom) ≫
            (J.hom ≫ ((i.inv ▷ q) ≫ ((l ◁ m) ≫ (ρ_ l).hom))) =
          (W ◁ i.hom) ≫
            (J.hom ≫ ((E.hom ◁ m) ≫ ((ρ_ E.hom).hom ≫ i.inv))) :=
      congrArg (fun z => (W ◁ i.hom) ≫ (J.hom ≫ z)) hTail
    have hSourceGroup :
        (W ◁ i.hom) ≫ J.hom ≫
            (i.inv ▷ q) ≫ (l ◁ m) ≫ (ρ_ l).hom =
          (W ◁ i.hom) ≫
            (J.hom ≫ ((i.inv ▷ q) ≫ ((l ◁ m) ≫ (ρ_ l).hom))) := by
      rfl
    have hTargetGroup :
        (W ◁ i.hom) ≫
            (J.hom ≫ ((E.hom ◁ m) ≫ ((ρ_ E.hom).hom ≫ i.inv))) =
          (W ◁ i.hom) ≫ leftCore ≫ i.inv := by
      have hTailAssoc :
          (E.hom ◁ m) ≫ ((ρ_ E.hom).hom ≫ i.inv) =
            ((E.hom ◁ m) ≫ (ρ_ E.hom).hom) ≫ i.inv :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          (E.hom ◁ m) (ρ_ E.hom).hom i.inv).symm
      have hJAssoc :
          J.hom ≫ ((E.hom ◁ m) ≫ ((ρ_ E.hom).hom ≫ i.inv)) =
            (J.hom ≫ ((E.hom ◁ m) ≫ (ρ_ E.hom).hom)) ≫ i.inv :=
        (congrArg (fun z => J.hom ≫ z) hTailAssoc).trans
          ((@Category.assoc targetHom targetCategory _ _ _ _
            J.hom ((E.hom ◁ m) ≫ (ρ_ E.hom).hom) i.inv).symm)
      change
        (W ◁ i.hom) ≫
            (J.hom ≫ ((E.hom ◁ m) ≫ ((ρ_ E.hom).hom ≫ i.inv))) =
          (W ◁ i.hom) ≫
            ((J.hom ≫ ((E.hom ◁ m) ≫ (ρ_ E.hom).hom)) ≫ i.inv)
      exact congrArg (fun z => (W ◁ i.hom) ≫ z) hJAssoc
    exact hSourceGroup.trans (hTailContext.trans hTargetGroup)
  have hRightFactor :
      (W ◁ i.hom) ≫ rightCore ≫ i.inv =
        (transportMap ▷ l) ≫
          (transportId ▷ l) ≫ (λ_ l).hom := by
    let P := W ◁ i.hom
    let mapE := transportMap ▷ E.hom
    let mapL := transportMap ▷ l
    let Ti := T ◁ i.hom
    let idE := transportId ▷ E.hom
    let idL := transportId ▷ l
    let Ui := 𝟙 X ◁ i.hom
    let lambdaE := (λ_ E.hom).hom
    let lambdaL := (λ_ l).hom
    have hGroup :
        (W ◁ i.hom) ≫ rightCore ≫ i.inv =
          P ≫ (mapE ≫ (idE ≫ (lambdaE ≫ i.inv))) := by
      dsimp only [P, mapE, idE, lambdaE, rightCore]
      simp only [Category.assoc]
    have hMoveMap :
        P ≫ (mapE ≫ (idE ≫ (lambdaE ≫ i.inv))) =
          mapL ≫ (Ti ≫ (idE ≫ (lambdaE ≫ i.inv))) := by
      calc
        P ≫ (mapE ≫ (idE ≫ (lambdaE ≫ i.inv))) =
            (P ≫ mapE) ≫ (idE ≫ (lambdaE ≫ i.inv)) :=
          (@Category.assoc targetHom targetCategory _ _ _ _
            P mapE (idE ≫ (lambdaE ≫ i.inv))).symm
        _ = (mapL ≫ Ti) ≫ (idE ≫ (lambdaE ≫ i.inv)) :=
          congrArg
            (fun z => z ≫ (idE ≫ (lambdaE ≫ i.inv))) hExchangeMap
        _ = mapL ≫ (Ti ≫ (idE ≫ (lambdaE ≫ i.inv))) :=
          @Category.assoc targetHom targetCategory _ _ _ _
            mapL Ti (idE ≫ (lambdaE ≫ i.inv))
    have hMoveId :
        mapL ≫ (Ti ≫ (idE ≫ (lambdaE ≫ i.inv))) =
          mapL ≫ (idL ≫ (Ui ≫ (lambdaE ≫ i.inv))) := by
      have hMiddle :
          Ti ≫ (idE ≫ (lambdaE ≫ i.inv)) =
            idL ≫ (Ui ≫ (lambdaE ≫ i.inv)) := by
        calc
          Ti ≫ (idE ≫ (lambdaE ≫ i.inv)) =
              (Ti ≫ idE) ≫ (lambdaE ≫ i.inv) :=
            (@Category.assoc targetHom targetCategory _ _ _ _
              Ti idE (lambdaE ≫ i.inv)).symm
          _ = (idL ≫ Ui) ≫ (lambdaE ≫ i.inv) :=
            congrArg (fun z => z ≫ (lambdaE ≫ i.inv)) hExchangeId
          _ = idL ≫ (Ui ≫ (lambdaE ≫ i.inv)) :=
            @Category.assoc targetHom targetCategory _ _ _ _
              idL Ui (lambdaE ≫ i.inv)
      exact congrArg (fun z => mapL ≫ z) hMiddle
    have hMoveLambda :
        mapL ≫ (idL ≫ (Ui ≫ (lambdaE ≫ i.inv))) =
          mapL ≫ (idL ≫ (lambdaL ≫ (i.hom ≫ i.inv))) := by
      have hMiddle : Ui ≫ (lambdaE ≫ i.inv) =
          lambdaL ≫ (i.hom ≫ i.inv) := by
        calc
          Ui ≫ (lambdaE ≫ i.inv) = (Ui ≫ lambdaE) ≫ i.inv :=
            (@Category.assoc targetHom targetCategory _ _ _ _
              Ui lambdaE i.inv).symm
          _ = (lambdaL ≫ i.hom) ≫ i.inv :=
            congrArg (fun z => z ≫ i.inv) hLambda
          _ = lambdaL ≫ (i.hom ≫ i.inv) :=
            @Category.assoc targetHom targetCategory _ _ _ _
              lambdaL i.hom i.inv
      exact congrArg (fun z => mapL ≫ (idL ≫ z)) hMiddle
    have hCancel :
        mapL ≫ (idL ≫ (lambdaL ≫ (i.hom ≫ i.inv))) =
          mapL ≫ (idL ≫ lambdaL) := by
      simp only [Iso.hom_inv_id, Category.comp_id]
    exact hGroup.trans (hMoveMap.trans (hMoveId.trans (hMoveLambda.trans hCancel)))
  have hCoreContext :
      (W ◁ i.hom) ≫ leftCore ≫ i.inv =
        (W ◁ i.hom) ≫ rightCore ≫ i.inv :=
    congrArg (fun z => (W ◁ i.hom) ≫ z ≫ i.inv) hCore
  exact hLeftFactor.trans (hCoreContext.trans hRightFactor)

end CategoryTheory.Bicategory.SpecifiedEquivalence

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- The exact image of the chosen inverse composite's identity-cap hom.
Every factor is existing chosen data; in particular the final mapId factor is
not identified with an identity cell. -/
private theorem unitCompositeMapIdImage_hom
    (hF : F.IsBiequivalence) (b : B) :
    let G := inversePseudofunctor hF
    let sigma := objPreimage hF (F.obj b)
    let kappaMapId := inversePrelaxMapIso hF (F.map (𝟙 b))
    let transportId := homTransportMapIdIso hF (F.obj b)
    F.map₂ ((F.comp G).mapId b).hom =
      kappaMapId.hom ≫
        (homTransport hF (F.obj b) (F.obj b)).map (F.mapId b).hom ≫
        transportId.hom ≫ (F.mapId sigma).inv := by
  let G := inversePseudofunctor hF
  let sigma := objPreimage hF (F.obj b)
  let kappaMapId := inversePrelaxMapIso hF (F.map (𝟙 b))
  let kappaId := inversePrelaxMapIso hF (𝟙 (F.obj b))
  let transportId := homTransportMapIdIso hF (F.obj b)
  let targetHom : Type v₂ := F.obj sigma ⟶ F.obj sigma
  let targetCategory : Category.{w₂} targetHom := inferInstance
  let mappedSource := F.map₂ (G.map₂ (F.mapId b).hom)
  let mappedCap := F.map₂ (G.mapId (F.obj b)).hom
  let transportMap :=
    (homTransport hF (F.obj b) (F.obj b)).map (F.mapId b).hom
  let finalCap := transportId.hom ≫ (F.mapId sigma).inv
  have hCompositeCap :
      ((F.comp G).mapId b).hom =
        G.map₂ (F.mapId b).hom ≫ (G.mapId (F.obj b)).hom :=
    rfl
  have hMapIdWord :
      F.map₂ (inversePrelaxMapIdIso hF (F.obj b)).hom =
        kappaId.hom ≫ finalCap := by
    have hLift := inversePrelaxMapIdIso_hom_map hF (F.obj b)
    have hImage := inversePrelaxMapIdImageIso_hom hF (F.obj b)
    change F.map₂ (inversePrelaxMapIdIso hF (F.obj b)).hom =
      (inversePrelaxMapIdImageIso hF (F.obj b)).hom at hLift
    change (inversePrelaxMapIdImageIso hF (F.obj b)).hom =
      kappaId.hom ≫ finalCap at hImage
    exact hLift.trans hImage
  have hGMapId :
      mappedCap =
        F.map₂ (inversePrelaxMapIdIso hF (F.obj b)).hom :=
    congrArg (fun I => F.map₂ I.hom)
      (inversePseudofunctor_mapId hF (F.obj b))
  have hKappa :
      mappedSource ≫ kappaId.hom =
        kappaMapId.hom ≫ transportMap := by
    exact inversePrelaxMapIso_naturality hF (F.mapId b).hom
  change F.map₂ ((F.comp G).mapId b).hom =
    kappaMapId.hom ≫ transportMap ≫ finalCap
  have hMappedCap := congrArg (fun η => F.map₂ η) hCompositeCap
  have hMapComp := F.toPrelaxFunctor.map₂_comp
    (G.map₂ (F.mapId b).hom)
    (G.mapId (F.obj b)).hom
  have hExpose :
      F.map₂ ((F.comp G).mapId b).hom =
        mappedSource ≫ mappedCap :=
    hMappedCap.trans hMapComp
  have hLiftCap : mappedCap = kappaId.hom ≫ finalCap :=
    hGMapId.trans hMapIdWord
  have hLiftContext :
      mappedSource ≫ mappedCap =
        mappedSource ≫ (kappaId.hom ≫ finalCap) :=
    congrArg (fun z => mappedSource ≫ z) hLiftCap
  have hGroup :
      mappedSource ≫ (kappaId.hom ≫ finalCap) =
        (mappedSource ≫ kappaId.hom) ≫ finalCap :=
    (@Category.assoc targetHom targetCategory _ _ _ _
      mappedSource kappaId.hom finalCap).symm
  have hKappaContext :
      (mappedSource ≫ kappaId.hom) ≫ finalCap =
        (kappaMapId.hom ≫ transportMap) ≫ finalCap :=
    congrArg (fun z => z ≫ finalCap) hKappa
  have hFinal :
      (kappaMapId.hom ≫ transportMap) ≫ finalCap =
        kappaMapId.hom ≫ transportMap ≫ finalCap :=
    @Category.assoc targetHom targetCategory _ _ _ _
      kappaMapId.hom transportMap finalCap
  exact hExpose.trans
    (hLiftContext.trans (hGroup.trans (hKappaContext.trans hFinal)))

/-- The mapped native identity word with both pseudofunctor caps cancelled in
fixed contexts. The mapped right-unitor inverse remains as the genuine final
factor. -/
private theorem unitIdentityMappedRightWord
    (hF : F.IsBiequivalence) (b : B) :
    let G := inversePseudofunctor hF
    let s := (unitPointEquivalence hF b).hom
    let p := G.map (F.map (𝟙 b))
    let kappa := inversePrelaxMapIso hF (F.map (𝟙 b))
    let transportMap :=
      (homTransport hF (F.obj b) (F.obj b)).map (F.mapId b).hom
    let transportId := homTransportMapIdIso hF (F.obj b)
    F.map₂ (((F.comp G).mapId b).hom ▷ s) ≫
        F.map₂ (λ_ s).hom ≫ F.map₂ (ρ_ s).inv =
      (F.mapComp p s).hom ≫
        (kappa.hom ▷ F.map s) ≫
        (transportMap ▷ F.map s) ≫
        (transportId.hom ▷ F.map s) ≫
        (λ_ (F.map s)).hom ≫ F.map₂ (ρ_ s).inv := by
  let G := inversePseudofunctor hF
  let sigma := objPreimage hF (F.obj b)
  let s := (unitPointEquivalence hF b).hom
  let p := G.map (F.map (𝟙 b))
  let sourceCap := ((F.comp G).mapId b).hom
  let kappa := inversePrelaxMapIso hF (F.map (𝟙 b))
  let transportMap :=
    (homTransport hF (F.obj b) (F.obj b)).map (F.mapId b).hom
  let transportId := homTransportMapIdIso hF (F.obj b)
  let mapIdSigma := F.mapId sigma
  let Q := F.mapComp (𝟙 sigma) s
  let Fs := F.map s
  let A := (F.mapComp p s).hom
  let kappaW := kappa.hom ▷ Fs
  let transportMapW := transportMap ▷ Fs
  let transportIdW := transportId.hom ▷ Fs
  let mapIdInvW := mapIdSigma.inv ▷ Fs
  let mapIdHomW := mapIdSigma.hom ▷ Fs
  let lambda := (λ_ Fs).hom
  let rhoInv := F.map₂ (ρ_ s).inv
  let capTail1 := transportId.hom ≫ mapIdSigma.inv
  let capTail0 := transportMap ≫ capTail1
  have hCap := unitCompositeMapIdImage_hom hF b
  change F.map₂ sourceCap = kappa.hom ≫ capTail0 at hCap
  have hCapWhiskeredRaw := congrArg (fun z => z ▷ Fs) hCap
  have hDistribute0 :
      ((kappa.hom ≫ capTail0) ▷ Fs) =
        kappaW ≫ (capTail0 ▷ Fs) :=
    Bicategory.comp_whiskerRight kappa.hom capTail0 Fs
  have hDistribute1 :
      (capTail0 ▷ Fs) =
        transportMapW ≫ (capTail1 ▷ Fs) :=
    Bicategory.comp_whiskerRight transportMap capTail1 Fs
  have hDistribute2 :
      (capTail1 ▷ Fs) = transportIdW ≫ mapIdInvW :=
    Bicategory.comp_whiskerRight transportId.hom mapIdSigma.inv Fs
  have hDistribute1Context :
      kappaW ≫ (capTail0 ▷ Fs) =
        kappaW ≫ (transportMapW ≫ (capTail1 ▷ Fs)) :=
    congrArg (fun z => kappaW ≫ z) hDistribute1
  have hDistribute2Context :
      kappaW ≫ (transportMapW ≫ (capTail1 ▷ Fs)) =
        kappaW ≫ (transportMapW ≫ (transportIdW ≫ mapIdInvW)) :=
    congrArg (fun z => kappaW ≫ (transportMapW ≫ z)) hDistribute2
  have hCapWhiskered :
      F.map₂ sourceCap ▷ Fs =
        kappaW ≫ (transportMapW ≫ (transportIdW ≫ mapIdInvW)) :=
    hCapWhiskeredRaw.trans
      (hDistribute0.trans
        (hDistribute1Context.trans hDistribute2Context))
  have hWhisker := F.map₂_whisker_right sourceCap s
  change F.map₂ (sourceCap ▷ s) =
    A ≫ ((F.map₂ sourceCap ▷ Fs) ≫ Q.inv) at hWhisker
  have hLambda := F.map₂_left_unitor s
  change F.map₂ (λ_ s).hom =
    Q.hom ≫ (mapIdHomW ≫ lambda) at hLambda
  have hWhiskerContext :
      F.map₂ (sourceCap ▷ s) ≫
          (F.map₂ (λ_ s).hom ≫ rhoInv) =
        (A ≫ ((F.map₂ sourceCap ▷ Fs) ≫ Q.inv)) ≫
          (F.map₂ (λ_ s).hom ≫ rhoInv) :=
    congrArg (fun z => z ≫ (F.map₂ (λ_ s).hom ≫ rhoInv)) hWhisker
  have hCapContext :
      (A ≫ ((F.map₂ sourceCap ▷ Fs) ≫ Q.inv)) ≫
          (F.map₂ (λ_ s).hom ≫ rhoInv) =
        (A ≫
            ((kappaW ≫
                (transportMapW ≫ (transportIdW ≫ mapIdInvW))) ≫ Q.inv)) ≫
          (F.map₂ (λ_ s).hom ≫ rhoInv) :=
    congrArg
      (fun z => (A ≫ (z ≫ Q.inv)) ≫
        (F.map₂ (λ_ s).hom ≫ rhoInv)) hCapWhiskered
  have hLambdaContext :
      (A ≫
          ((kappaW ≫
              (transportMapW ≫ (transportIdW ≫ mapIdInvW))) ≫ Q.inv)) ≫
          (F.map₂ (λ_ s).hom ≫ rhoInv) =
        (A ≫
          ((kappaW ≫
              (transportMapW ≫ (transportIdW ≫ mapIdInvW))) ≫ Q.inv)) ≫
          ((Q.hom ≫ (mapIdHomW ≫ lambda)) ≫ rhoInv) :=
    congrArg
      (fun z =>
        (A ≫
          ((kappaW ≫
              (transportMapW ≫ (transportIdW ≫ mapIdInvW))) ≫ Q.inv)) ≫
          (z ≫ rhoInv)) hLambda
  have hCancel :
      (A ≫
          ((kappaW ≫
              (transportMapW ≫ (transportIdW ≫ mapIdInvW))) ≫ Q.inv)) ≫
          ((Q.hom ≫ (mapIdHomW ≫ lambda)) ≫ rhoInv) =
        A ≫
          (kappaW ≫
            (transportMapW ≫
              (transportIdW ≫ (lambda ≫ rhoInv)))) := by
    let targetHom : Type v₂ :=
      F.obj (G.obj (F.obj b)) ⟶ F.obj b
    let targetCategory : Category.{w₂} targetHom := inferInstance
    let qTail := Q.hom ≫ (mapIdHomW ≫ (lambda ≫ rhoInv))
    let afterQ := mapIdHomW ≫ (lambda ≫ rhoInv)
    let finalTail := lambda ≫ rhoInv
    have hRightTail :
        (Q.hom ≫ (mapIdHomW ≫ lambda)) ≫ rhoInv = qTail := by
      change (Q.hom ≫ (mapIdHomW ≫ lambda)) ≫ rhoInv =
        Q.hom ≫ (mapIdHomW ≫ (lambda ≫ rhoInv))
      exact
        (@Category.assoc targetHom targetCategory _ _ _ _
          Q.hom (mapIdHomW ≫ lambda) rhoInv).trans
          (congrArg (fun z => Q.hom ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              mapIdHomW lambda rhoInv))
    have hKGroup :
        (kappaW ≫
            (transportMapW ≫ (transportIdW ≫ mapIdInvW))) ≫
            (Q.inv ≫ qTail) =
          kappaW ≫
            (transportMapW ≫
              (transportIdW ≫ (mapIdInvW ≫ (Q.inv ≫ qTail)))) := by
      calc
        (kappaW ≫
            (transportMapW ≫ (transportIdW ≫ mapIdInvW))) ≫
            (Q.inv ≫ qTail) =
          kappaW ≫
            ((transportMapW ≫ (transportIdW ≫ mapIdInvW)) ≫
              (Q.inv ≫ qTail)) :=
            @Category.assoc targetHom targetCategory _ _ _ _
              kappaW
              (transportMapW ≫ (transportIdW ≫ mapIdInvW))
              (Q.inv ≫ qTail)
        _ = kappaW ≫
            (transportMapW ≫
              ((transportIdW ≫ mapIdInvW) ≫ (Q.inv ≫ qTail))) :=
          congrArg (fun z => kappaW ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              transportMapW (transportIdW ≫ mapIdInvW)
              (Q.inv ≫ qTail))
        _ = kappaW ≫
            (transportMapW ≫
              (transportIdW ≫ (mapIdInvW ≫ (Q.inv ≫ qTail)))) :=
          congrArg (fun z => kappaW ≫ (transportMapW ≫ z))
            (@Category.assoc targetHom targetCategory _ _ _ _
              transportIdW mapIdInvW (Q.inv ≫ qTail))
    have hSourceGroup :
        (A ≫
            ((kappaW ≫
                (transportMapW ≫ (transportIdW ≫ mapIdInvW))) ≫ Q.inv)) ≫
            ((Q.hom ≫ (mapIdHomW ≫ lambda)) ≫ rhoInv) =
          A ≫
            (kappaW ≫
              (transportMapW ≫
                (transportIdW ≫
                  (mapIdInvW ≫ (Q.inv ≫ qTail))))) := by
      let K := kappaW ≫
        (transportMapW ≫ (transportIdW ≫ mapIdInvW))
      let e0 := congrArg
        (fun z => (A ≫ (K ≫ Q.inv)) ≫ z) hRightTail
      let e1 := @Category.assoc targetHom targetCategory _ _ _ _
        A (K ≫ Q.inv) qTail
      let e2 := congrArg (fun z => A ≫ z)
        (@Category.assoc targetHom targetCategory _ _ _ _
          K Q.inv qTail)
      let e3 := congrArg (fun z => A ≫ z) hKGroup
      exact e0.trans (e1.trans (e2.trans e3))
    have hQCancel : Q.inv ≫ qTail = afterQ := by
      change Q.inv ≫ (Q.hom ≫ afterQ) = afterQ
      have hQGroup : Q.inv ≫ (Q.hom ≫ afterQ) =
          (Q.inv ≫ Q.hom) ≫ afterQ :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          Q.inv Q.hom afterQ).symm
      have hQIdentity := congrArg (fun z => z ≫ afterQ) Q.inv_hom_id
      exact hQGroup.trans (hQIdentity.trans (Category.id_comp afterQ))
    have hQContext :
        A ≫
            (kappaW ≫
              (transportMapW ≫
                (transportIdW ≫
                  (mapIdInvW ≫ (Q.inv ≫ qTail))))) =
          A ≫
            (kappaW ≫
              (transportMapW ≫
                (transportIdW ≫ (mapIdInvW ≫ afterQ)))) :=
      congrArg
        (fun z => A ≫
          (kappaW ≫
            (transportMapW ≫ (transportIdW ≫ (mapIdInvW ≫ z))))) hQCancel
    have hMapIdPair :
        mapIdInvW ≫ mapIdHomW = 𝟙 _ :=
      Bicategory.inv_hom_whiskerRight mapIdSigma Fs
    have hMapIdCancel : mapIdInvW ≫ afterQ = finalTail := by
      change mapIdInvW ≫ (mapIdHomW ≫ finalTail) = finalTail
      have hMapIdGroup : mapIdInvW ≫ (mapIdHomW ≫ finalTail) =
          (mapIdInvW ≫ mapIdHomW) ≫ finalTail :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          mapIdInvW mapIdHomW finalTail).symm
      have hMapIdIdentity := congrArg (fun z => z ≫ finalTail) hMapIdPair
      exact hMapIdGroup.trans (hMapIdIdentity.trans (Category.id_comp finalTail))
    have hMapIdContext :
        A ≫
            (kappaW ≫
              (transportMapW ≫
                (transportIdW ≫ (mapIdInvW ≫ afterQ)))) =
          A ≫
            (kappaW ≫
              (transportMapW ≫
                (transportIdW ≫ finalTail))) :=
      congrArg
        (fun z => A ≫
          (kappaW ≫
            (transportMapW ≫ (transportIdW ≫ z)))) hMapIdCancel
    exact hSourceGroup.trans (hQContext.trans hMapIdContext)
  exact hWhiskerContext.trans
    (hCapContext.trans (hLambdaContext.trans hCancel))

/-- The actual native identity equation for the future unit comparison after
applying F. The target identity-pseudofunctor cap remains in the statement;
the proof uses only its native reflexive value. -/
theorem unitNaturalityIso_identity_image
    (hF : F.IsBiequivalence) (b : B) :
    let G := inversePseudofunctor hF
    let s := (unitPointEquivalence hF b).hom
    let N := unitNaturalityIso hF (𝟙 b)
    let I := Pseudofunctor.id B
    F.map₂ (N.hom ≫ (s ◁ (I.mapId b).hom)) =
      F.map₂
        ((((F.comp G).mapId b).hom ▷ s) ≫
          (λ_ s).hom ≫ (ρ_ s).inv) := by
  let G := inversePseudofunctor hF
  let E := objObjPreimageEquivalence hF (F.obj b)
  let s := (unitPointEquivalence hF b).hom
  let N := unitNaturalityIso hF (𝟙 b)
  let I := Pseudofunctor.id B
  let J := unitNaturalityImageIso hF (𝟙 b)
  have hN : F.map₂ N.hom = J.hom :=
    unitNaturalityIso_hom_map hF (𝟙 b)
  have hTargetCap : (I.mapId b).hom = 𝟙 (𝟙 b) := rfl
  change F.map₂ (N.hom ≫ (s ◁ (I.mapId b).hom)) =
    F.map₂ ((((F.comp G).mapId b).hom ▷ s) ≫
      (λ_ s).hom ≫ (ρ_ s).inv)
  rw [F.toPrelaxFunctor.map₂_comp N.hom (s ◁ (I.mapId b).hom)]
  rw [F.toPrelaxFunctor.map₂_comp
    (((F.comp G).mapId b).hom ▷ s)
    ((λ_ s).hom ≫ (ρ_ s).inv)]
  have hUnitorMap := F.toPrelaxFunctor.map₂_comp
    (λ_ s).hom (ρ_ s).inv
  have hRightExposure :
      F.map₂ (((F.comp G).mapId b).hom ▷ s) ≫
          F.map₂ ((λ_ s).hom ≫ (ρ_ s).inv) =
        F.map₂ (((F.comp G).mapId b).hom ▷ s) ≫
          F.map₂ (λ_ s).hom ≫ F.map₂ (ρ_ s).inv :=
    congrArg (fun z => F.map₂ (((F.comp G).mapId b).hom ▷ s) ≫ z)
      hUnitorMap
  refine Eq.trans ?_ hRightExposure.symm
  have hTargetMapped : F.map₂ (s ◁ (I.mapId b).hom) = 𝟙 (F.map (s ≫ 𝟙 b)) := by
    change F.map₂ (s ◁ 𝟙 (𝟙 b)) = 𝟙 (F.map (s ≫ 𝟙 b))
    exact (congrArg (fun η => F.map₂ η) (Bicategory.whiskerLeft_id s (𝟙 b))).trans
      (F.toPrelaxFunctor.map₂_id (s ≫ 𝟙 b))
  have hLeftExposure :
      F.map₂ N.hom ≫ F.map₂ (s ◁ (I.mapId b).hom) = J.hom := by
    have hIdContext := congrArg (fun z => F.map₂ N.hom ≫ z) hTargetMapped
    exact hIdContext.trans ((Category.comp_id _).trans hN)
  refine hLeftExposure.trans ?_
  let q := F.map (𝟙 b)
  let p := G.map q
  let W := (homTransport hF (F.obj b) (F.obj b)).obj q
  let ef := unitPointHomImageIso hF b
  let kappa := inversePrelaxMapIso hF q
  let transportMap :=
    (homTransport hF (F.obj b) (F.obj b)).map (F.mapId b).hom
  let transportId := homTransportMapIdIso hF (F.obj b)
  let transportCounit :=
    Bicategory.SpecifiedEquivalence.transportCounitIso
      E.toSpecified E.toSpecified q
  let A := (F.mapComp p s).hom
  let Bcell := kappa.hom ▷ F.map s
  let Ccell := W ◁ ef.hom
  let Dcell := transportCounit.hom
  let Ecell := ef.inv ▷ q
  let m := (F.mapId b).hom
  let mappedM := F.map s ◁ m
  let rhoHom := (ρ_ (F.map s)).hom
  let rhoInv := F.map₂ (ρ_ s).inv
  let lambda := (λ_ (F.map s)).hom
  let imageCore :=
    Ccell ≫ (Dcell ≫ (Ecell ≫ (mappedM ≫ rhoHom)))
  let targetCore :=
    (transportMap ▷ F.map s) ≫
      ((transportId.hom ▷ F.map s) ≫ lambda)
  have hJWord := unitNaturalityImageIso_hom hF (𝟙 b)
  change J.hom =
    A ≫ (Bcell ≫
      (Ccell ≫ (Dcell ≫ (Ecell ≫ (F.mapComp s (𝟙 b)).inv)))) at hJWord
  have hFinal := F.mapComp_id_right_inv s
  change (F.mapComp s (𝟙 b)).inv =
    mappedM ≫ (rhoHom ≫ rhoInv) at hFinal
  have hFinalContext :
      A ≫ (Bcell ≫
          (Ccell ≫ (Dcell ≫ (Ecell ≫ (F.mapComp s (𝟙 b)).inv)))) =
        A ≫ (Bcell ≫
          (Ccell ≫ (Dcell ≫
            (Ecell ≫ (mappedM ≫ (rhoHom ≫ rhoInv)))))) :=
    congrArg
      (fun z => A ≫
        (Bcell ≫ (Ccell ≫ (Dcell ≫ (Ecell ≫ z))))) hFinal
  have hImageGroup :
      A ≫ (Bcell ≫
          (Ccell ≫ (Dcell ≫
            (Ecell ≫ (mappedM ≫ (rhoHom ≫ rhoInv)))))) =
        A ≫ (Bcell ≫ (imageCore ≫ rhoInv)) := by
    let targetHom : Type v₂ := F.obj (G.obj (F.obj b)) ⟶ F.obj b
    let targetCategory : Category.{w₂} targetHom := inferInstance
    have hM := (@Category.assoc targetHom targetCategory _ _ _ _
      mappedM rhoHom rhoInv).symm
    have hE : Ecell ≫ (mappedM ≫ (rhoHom ≫ rhoInv)) =
        (Ecell ≫ (mappedM ≫ rhoHom)) ≫ rhoInv :=
      (congrArg (fun z => Ecell ≫ z) hM).trans
        ((@Category.assoc targetHom targetCategory _ _ _ _
          Ecell (mappedM ≫ rhoHom) rhoInv).symm)
    have hD : Dcell ≫ (Ecell ≫ (mappedM ≫ (rhoHom ≫ rhoInv))) =
        (Dcell ≫ (Ecell ≫ (mappedM ≫ rhoHom))) ≫ rhoInv :=
      (congrArg (fun z => Dcell ≫ z) hE).trans
        ((@Category.assoc targetHom targetCategory _ _ _ _
          Dcell (Ecell ≫ (mappedM ≫ rhoHom)) rhoInv).symm)
    have hC : Ccell ≫ (Dcell ≫ (Ecell ≫ (mappedM ≫ (rhoHom ≫ rhoInv)))) =
        imageCore ≫ rhoInv :=
      (congrArg (fun z => Ccell ≫ z) hD).trans
        ((@Category.assoc targetHom targetCategory _ _ _ _
          Ccell (Dcell ≫ (Ecell ≫ (mappedM ≫ rhoHom))) rhoInv).symm)
    exact congrArg (fun z => A ≫ (Bcell ≫ z)) hC
  have hJCommon :
      J.hom = A ≫ (Bcell ≫ (imageCore ≫ rhoInv)) :=
    hJWord.trans (hFinalContext.trans hImageGroup)
  have hImage :=
    Bicategory.SpecifiedEquivalence.transportCounit_identity_image_dressing
      E m ef
  change imageCore = targetCore at hImage
  have hImageContext :
      A ≫ (Bcell ≫ (imageCore ≫ rhoInv)) =
        A ≫ (Bcell ≫ (targetCore ≫ rhoInv)) :=
    congrArg (fun z => A ≫ (Bcell ≫ (z ≫ rhoInv))) hImage
  have hRight := unitIdentityMappedRightWord hF b
  change
    F.map₂ (((F.comp G).mapId b).hom ▷ s) ≫
        F.map₂ (λ_ s).hom ≫ rhoInv =
      A ≫
        (Bcell ≫
          ((transportMap ▷ F.map s) ≫
            ((transportId.hom ▷ F.map s) ≫ (lambda ≫ rhoInv)))) at hRight
  have hTargetGroup :
      A ≫ (Bcell ≫ (targetCore ≫ rhoInv)) =
        A ≫
          (Bcell ≫
            ((transportMap ▷ F.map s) ≫
              ((transportId.hom ▷ F.map s) ≫ (lambda ≫ rhoInv)))) := by
    let targetHom : Type v₂ := F.obj (G.obj (F.obj b)) ⟶ F.obj b
    let targetCategory : Category.{w₂} targetHom := inferInstance
    have hT : targetCore ≫ rhoInv =
        (transportMap ▷ F.map s) ≫
          ((transportId.hom ▷ F.map s) ≫ (lambda ≫ rhoInv)) :=
      (@Category.assoc targetHom targetCategory _ _ _ _
        (transportMap ▷ F.map s) ((transportId.hom ▷ F.map s) ≫ lambda)
        rhoInv).trans
        (congrArg (fun z => (transportMap ▷ F.map s) ≫ z)
          (@Category.assoc targetHom targetCategory _ _ _ _
            (transportId.hom ▷ F.map s) lambda rhoInv))
    exact congrArg (fun z => A ≫ (Bcell ≫ z)) hT
  have hRightCommon :
      F.map₂ (((F.comp G).mapId b).hom ▷ s) ≫
          F.map₂ (λ_ s).hom ≫ rhoInv =
        A ≫ (Bcell ≫ (targetCore ≫ rhoInv)) :=
    hRight.trans hTargetGroup.symm
  exact hJCommon.trans (hImageContext.trans hRightCommon.symm)

/-- Identity compatibility of the reflected chosen-unit comparison. This is
the literal native StrongTrans identity equation, reflected from the checked
mapped equation without replacing either pseudofunctor identity cap. -/
theorem unitNaturalityIso_identity
    (hF : F.IsBiequivalence) (b : B) :
    let G := inversePseudofunctor hF
    let P := F.comp G
    let I := Pseudofunctor.id B
    let s := (unitPointEquivalence hF b).hom
    let N := unitNaturalityIso hF (𝟙 b)
    N.hom ≫ (s ◁ (I.mapId b).hom) =
      ((P.mapId b).hom ▷ s) ≫ (λ_ s).hom ≫ (ρ_ s).inv := by
  let G := inversePseudofunctor hF
  let P := F.comp G
  let I := Pseudofunctor.id B
  let sourceObj := G.obj (F.obj b)
  let s := (unitPointEquivalence hF b).hom
  let N := unitNaturalityIso hF (𝟙 b)
  let H := F.toPrelaxFunctor.mapFunctor sourceObj b
  let _ : H.IsEquivalence := hF.mapFunctor_isEquivalence sourceObj b
  let FF := Functor.FullyFaithful.ofFullyFaithful H
  have hMapped := unitNaturalityIso_identity_image hF b
  change N.hom ≫ (s ◁ (I.mapId b).hom) =
    ((P.mapId b).hom ▷ s) ≫ (λ_ s).hom ≫ (ρ_ s).inv
  apply FF.map_injective
  change F.map₂ (N.hom ≫ (s ◁ (I.mapId b).hom)) =
    F.map₂ (((P.mapId b).hom ▷ s) ≫ (λ_ s).hom ≫ (ρ_ s).inv)
  exact hMapped

end CategoryTheory.Pseudofunctor.IsBiequivalence
