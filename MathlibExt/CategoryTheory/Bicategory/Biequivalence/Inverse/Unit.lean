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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Transport

/-!
# Unit laws of chosen lifted inverse comparisons

The complete left and right unit equations retain the actual identity
and composition lifts. These equations do not supply the still-separate
lifted associator or either comparison equivalence of pseudofunctors.
In particular, this module does not assert a QuasiInverse.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- The lifted identity and composition comparisons satisfy the left-unit law.
This is the exact prospective-pseudofunctor field, proved without assembling or
assuming a pseudofunctor structure on the chosen inverse carrier. -/
theorem inversePrelaxMapIdIso_leftUnitor (hF : F.IsBiequivalence)
    {c d : C} (f : c ⟶ d) :
    (inversePrelax hF).map₂ (λ_ f).hom =
      (inversePrelaxMapCompIso hF (𝟙 c) f).hom ≫
        (inversePrelaxMapIdIso hF c).hom ▷ (inversePrelax hF).map f ≫
        (λ_ ((inversePrelax hF).map f)).hom := by
  let G := inversePrelax hF
  let Wf := (homTransport hF c d).obj f
  let WId := (homTransport hF c c).obj (𝟙 c)
  let WLambda := (homTransport hF c d).map (λ_ f).hom
  let kappaF := inversePrelaxMapIso hF f
  let kappaIdF := inversePrelaxMapIso hF (𝟙 c ≫ f)
  let kappaId := inversePrelaxMapIso hF (𝟙 c)
  let omega := homTransportMapCompIso hF (𝟙 c) f
  let ident := homTransportMapIdIso hF c
  let imageComp := inversePrelaxMapCompImageIso hF (𝟙 c) f
  let imageId := inversePrelaxMapIdImageIso hF c
  have hKappa := inversePrelaxMapIso_naturality hF (λ_ f).hom
  change F.map₂ (G.map₂ (λ_ f).hom) ≫ kappaF.hom =
    kappaIdF.hom ≫ WLambda at hKappa
  have hW := homTransportMapIdIso_leftUnitor hF f
  change WLambda =
    omega.hom ≫ (ident.hom ▷ Wf) ≫ (λ_ Wf).hom at hW
  have hWhisker :=
    F.map₂_whisker_right (inversePrelaxMapIdIso hF c).hom (G.map f)
  have hUnitor := F.map₂_left_unitor (G.map f)
  let sigmaC := objPreimage hF c
  have hUnitorTyped :
      F.map₂ (λ_ (G.map f)).hom =
        (F.mapComp (𝟙 sigmaC) (G.map f)).hom ≫
          ((F.mapId sigmaC).hom ▷ F.map (G.map f)) ≫
            (λ_ (F.map (G.map f))).hom := by
    change F.map₂ (λ_ (G.map f)).hom =
      (F.mapComp (𝟙 sigmaC) (G.map f)).hom ≫
        ((F.mapId sigmaC).hom ▷ F.map (G.map f)) ≫
          (λ_ (F.map (G.map f))).hom at hUnitor
    exact hUnitor
  have hIdImage := inversePrelaxMapIdIso_hom_map hF c
  change F.map₂ (inversePrelaxMapIdIso hF c).hom = imageId.hom at hIdImage
  have hCompImage := inversePrelaxMapCompIso_hom_map hF (𝟙 c) f
  change F.map₂ (inversePrelaxMapCompIso hF (𝟙 c) f).hom =
    imageComp.hom at hCompImage
  let idWhisker :=
    (inversePrelaxMapIdIso hF c).hom ▷ G.map f
  let unitorCell := (λ_ (G.map f)).hom
  have hTailMap :
      F.map₂ (idWhisker ≫ unitorCell) =
        F.map₂ idWhisker ≫ F.map₂ unitorCell :=
    F.toPrelaxFunctor.map₂_comp idWhisker unitorCell
  have hTailCtx := congrArg
    (fun z => F.map₂ (inversePrelaxMapCompIso hF (𝟙 c) f).hom ≫ z)
    hTailMap
  dsimp only [idWhisker, unitorCell] at hTailCtx
  let imageBefore :=
    imageComp.hom ≫
      (F.mapComp (G.map (𝟙 c)) (G.map f)).hom ≫
        (imageId.hom ▷ F.map (G.map f)) ≫
          (F.mapComp (𝟙 sigmaC) (G.map f)).inv ≫
            F.map₂ (λ_ (G.map f)).hom
  let imageAfter :=
    imageComp.hom ≫
      (F.mapComp (G.map (𝟙 c)) (G.map f)).hom ≫
        (imageId.hom ▷ F.map (G.map f)) ≫
          (F.mapComp (𝟙 sigmaC) (G.map f)).inv ≫
            ((F.mapComp (𝟙 sigmaC) (G.map f)).hom ≫
              ((F.mapId sigmaC).hom ▷ F.map (G.map f)) ≫
                (λ_ (F.map (G.map f))).hom)
  have hUnitorCtx : imageBefore = imageAfter :=
    congrArg
      (fun z =>
        imageComp.hom ≫
          (F.mapComp (G.map (𝟙 c)) (G.map f)).hom ≫
            (imageId.hom ▷ F.map (G.map f)) ≫
              (F.mapComp (𝟙 sigmaC) (G.map f)).inv ≫ z)
      hUnitorTyped
  let pCell := (F.mapComp (G.map (𝟙 c)) (G.map f)).hom
  let iCell := imageId.hom ▷ F.map (G.map f)
  let qCell := (F.mapComp (𝟙 sigmaC) (G.map f)).inv
  let lCell := F.map₂ (λ_ (G.map f)).hom
  let imageGrouped := imageComp.hom ≫ ((pCell ≫ iCell ≫ qCell) ≫ lCell)
  have hInnerAssoc :
      (pCell ≫ iCell ≫ qCell) ≫ lCell =
        pCell ≫ iCell ≫ qCell ≫ lCell := by
    calc
      (pCell ≫ (iCell ≫ qCell)) ≫ lCell =
          pCell ≫ ((iCell ≫ qCell) ≫ lCell) :=
        Category.assoc pCell (iCell ≫ qCell) lCell
      _ = pCell ≫ (iCell ≫ (qCell ≫ lCell)) :=
        congrArg (fun z => pCell ≫ z) (Category.assoc iCell qCell lCell)
  have hBefore : imageGrouped = imageBefore :=
    congrArg (fun z => imageComp.hom ≫ z) hInnerAssoc
  have hPaste : imageGrouped = imageAfter :=
    hBefore.trans hUnitorCtx
  let expandedComp :=
    kappaIdF.hom ≫ omega.hom ≫
      (kappaId.inv ▷ Wf) ≫
        (F.map (G.map (𝟙 c)) ◁ kappaF.inv) ≫
          (F.mapComp (G.map (𝟙 c)) (G.map f)).inv
  let expandedId :=
    kappaId.hom ≫ ident.hom ≫ (F.mapId sigmaC).inv
  let expandedAfter :=
    expandedComp ≫
      (F.mapComp (G.map (𝟙 c)) (G.map f)).hom ≫
        (expandedId ▷ F.map (G.map f)) ≫
          (F.mapComp (𝟙 sigmaC) (G.map f)).inv ≫
            ((F.mapComp (𝟙 sigmaC) (G.map f)).hom ≫
              ((F.mapId sigmaC).hom ▷ F.map (G.map f)) ≫
                (λ_ (F.map (G.map f))).hom)
  have hImageComp := inversePrelaxMapCompImageIso_hom hF (𝟙 c) f
  change imageComp.hom = expandedComp at hImageComp
  have hImageId := inversePrelaxMapIdImageIso_hom hF c
  change imageId.hom = expandedId at hImageId
  have hExpand : imageAfter = expandedAfter := by
    dsimp only [imageAfter, expandedAfter]
    rw [hImageComp, hImageId]
    rfl
  have hExchangeKappa :
      (kappaId.inv ▷ Wf) ≫
          (F.map (G.map (𝟙 c)) ◁ kappaF.inv) =
        (WId ◁ kappaF.inv) ≫
          (kappaId.inv ▷ F.map (G.map f)) :=
    (Bicategory.whisker_exchange kappaId.inv kappaF.inv).symm
  have hExchangeIdent :
      (WId ◁ kappaF.inv) ≫
          (ident.hom ▷ F.map (G.map f)) =
        (ident.hom ▷ Wf) ≫
          (𝟙 (F.obj sigmaC) ◁ kappaF.inv) :=
    Bicategory.whisker_exchange ident.hom kappaF.inv
  have hUnitorKappa :
      (𝟙 (F.obj sigmaC) ◁ kappaF.inv) ≫
          (λ_ (F.map (G.map f))).hom =
        (λ_ Wf).hom ≫ kappaF.inv :=
    Bicategory.leftUnitor_naturality kappaF.inv
  have hCollapsed :
      expandedAfter =
        kappaIdF.hom ≫ omega.hom ≫
          (ident.hom ▷ Wf) ≫ (λ_ Wf).hom ≫ kappaF.inv := by
    let sigmaD := objPreimage hF d
    let A0 : F.obj sigmaC ⟶ F.obj sigmaC :=
      F.map (G.map (𝟙 c))
    let B0 : F.obj sigmaC ⟶ F.obj sigmaD :=
      F.map (G.map f)
    let FI0 : F.obj sigmaC ⟶ F.obj sigmaC :=
      F.map (𝟙 sigmaC)
    let HC : Category.{w₂} (F.obj sigmaC ⟶ F.obj sigmaD) :=
      inferInstance
    let X0 : F.obj sigmaC ⟶ F.obj sigmaD :=
      F.map (G.map (𝟙 c ≫ f))
    let X1 : F.obj sigmaC ⟶ F.obj sigmaD :=
      (homTransport hF c d).obj (𝟙 c ≫ f)
    let X2 : F.obj sigmaC ⟶ F.obj sigmaD := WId ≫ Wf
    let X3 : F.obj sigmaC ⟶ F.obj sigmaD := A0 ≫ Wf
    let X4 : F.obj sigmaC ⟶ F.obj sigmaD := A0 ≫ B0
    let X5 : F.obj sigmaC ⟶ F.obj sigmaD :=
      F.map (G.map (𝟙 c) ≫ G.map f)
    let P := F.mapComp (G.map (𝟙 c)) (G.map f)
    let Q := F.mapComp (𝟙 sigmaC) (G.map f)
    let FI := F.mapId sigmaC
    let prefix0 : X0 ⟶ X1 := kappaIdF.hom
    let prefix1 : X1 ⟶ X2 := omega.hom
    let kInvW : X2 ⟶ X3 :=
      kappaId.inv ▷ Wf
    let aKInv : X3 ⟶ X4 :=
      A0 ◁ kappaF.inv
    let pInv : X4 ⟶ X5 := P.inv
    let pHom : X5 ⟶ X4 := P.hom
    let kHomB : A0 ≫ B0 ⟶ WId ≫ B0 :=
      kappaId.hom ▷ B0
    let identB : WId ≫ B0 ⟶ 𝟙 (F.obj sigmaC) ≫ B0 :=
      ident.hom ▷ B0
    let fiInvB : 𝟙 (F.obj sigmaC) ≫ B0 ⟶ FI0 ≫ B0 :=
      FI.inv ▷ B0
    let qInv := Q.inv
    let qHom := Q.hom
    let fiHomB : FI0 ≫ B0 ⟶ 𝟙 (F.obj sigmaC) ≫ B0 :=
      FI.hom ▷ B0
    let lambdaB := (λ_ B0).hom
    let wKInv : WId ≫ Wf ⟶ WId ≫ B0 :=
      WId ◁ kappaF.inv
    let kInvB : WId ≫ B0 ⟶ A0 ≫ B0 :=
      kappaId.inv ▷ B0
    let identW : WId ≫ Wf ⟶ 𝟙 (F.obj sigmaC) ≫ Wf :=
      ident.hom ▷ Wf
    let idKInv :
        𝟙 (F.obj sigmaC) ≫ Wf ⟶
          𝟙 (F.obj sigmaC) ≫ B0 :=
      𝟙 (F.obj sigmaC) ◁ kappaF.inv
    let lambdaW := (λ_ Wf).hom
    let expandedIdRight :=
      (kappaId.hom ≫ ident.hom ≫ FI.inv) ▷ B0
    have eExpandRight :
        expandedIdRight = kHomB ≫ identB ≫ fiInvB := by
      have eFirst :=
        Bicategory.comp_whiskerRight kappaId.hom
          (ident.hom ≫ FI.inv) B0
      have eSecond :=
        Bicategory.comp_whiskerRight ident.hom FI.inv B0
      exact eFirst.trans
        (congrArg (fun z => (kappaId.hom ▷ B0) ≫ z) eSecond)
    have eP : pInv ≫ pHom = 𝟙 (A0 ≫ B0) := P.inv_hom_id
    have eQ : qInv ≫ qHom = 𝟙 (FI0 ≫ B0) := Q.inv_hom_id
    have eKappa :
        kInvB ≫ kHomB = 𝟙 (WId ≫ B0) :=
      Bicategory.inv_hom_whiskerRight kappaId B0
    let kTail : X4 ⟶ FI0 ≫ B0 :=
      kHomB ≫ identB ≫ fiInvB
    let afterK : WId ≫ B0 ⟶ FI0 ≫ B0 :=
      identB ≫ fiInvB
    have eDropId : 𝟙 X4 ≫ kTail = kTail :=
      HC.id_comp kTail
    have eDropUnderK :
        kInvB ≫ 𝟙 X4 ≫ kTail = kInvB ≫ kTail :=
      congrArg (fun z : X4 ⟶ (FI0 ≫ B0) => kInvB ≫ z) eDropId
    have eAssocK :
        kInvB ≫ kTail = (kInvB ≫ kHomB) ≫ afterK := by
      dsimp only [kTail, afterK]
      exact (HC.assoc kInvB kHomB (identB ≫ fiInvB)).symm
    have eCancelK :
        (kInvB ≫ kHomB) ≫ afterK = 𝟙 (WId ≫ B0) ≫ afterK :=
      congrArg
        (fun z : (WId ≫ B0) ⟶ (WId ≫ B0) => z ≫ afterK) eKappa
    have eKappaTail :
        kInvB ≫ 𝟙 X4 ≫ (kHomB ≫ identB ≫ fiInvB) =
          identB ≫ fiInvB := by
      change kInvB ≫ 𝟙 X4 ≫ kTail = afterK
      exact eDropUnderK.trans
        (eAssocK.trans (eCancelK.trans (HC.id_comp afterK)))
    have eFI :
        fiInvB ≫ fiHomB =
          𝟙 (𝟙 (F.obj sigmaC) ≫ B0) :=
      Bicategory.inv_hom_whiskerRight FI B0
    have eExchangeKappa :
        kInvW ≫ aKInv = wKInv ≫ kInvB := by
      exact hExchangeKappa
    have eExchangeIdent :
        wKInv ≫ identB = identW ≫ idKInv := by
      exact hExchangeIdent
    have eUnitor :
        idKInv ≫ lambdaB = lambdaW ≫ kappaF.inv := by
      exact hUnitorKappa
    let rest : X5 ⟶ B0 :=
      pHom ≫ expandedIdRight ≫ qInv ≫ qHom ≫ fiHomB ≫ lambdaB
    have hAssoc3 :
        (aKInv ≫ pInv) ≫ rest = aKInv ≫ pInv ≫ rest :=
      HC.assoc aKInv pInv rest
    have hAssoc2 :
        (kInvW ≫ aKInv ≫ pInv) ≫ rest =
          kInvW ≫ aKInv ≫ pInv ≫ rest :=
      (HC.assoc kInvW (aKInv ≫ pInv) rest).trans
        (congrArg (fun z : X3 ⟶ B0 => kInvW ≫ z) hAssoc3)
    have hAssoc1 :
        (prefix1 ≫ kInvW ≫ aKInv ≫ pInv) ≫ rest =
          prefix1 ≫ kInvW ≫ aKInv ≫ pInv ≫ rest :=
      (HC.assoc prefix1 (kInvW ≫ aKInv ≫ pInv) rest).trans
        (congrArg (fun z : X2 ⟶ B0 => prefix1 ≫ z) hAssoc2)
    have hAssocExpanded :
        (prefix0 ≫ prefix1 ≫ kInvW ≫ aKInv ≫ pInv) ≫ rest =
          prefix0 ≫ prefix1 ≫ kInvW ≫ aKInv ≫ pInv ≫ rest :=
      (HC.assoc prefix0 (prefix1 ≫ kInvW ≫ aKInv ≫ pInv) rest).trans
        (congrArg (fun z : X1 ⟶ B0 => prefix0 ≫ z) hAssoc1)
    change
      (prefix0 ≫ prefix1 ≫ kInvW ≫ aKInv ≫ pInv) ≫ rest =
        prefix0 ≫ prefix1 ≫ identW ≫ lambdaW ≫ kappaF.inv
    refine Eq.trans hAssocExpanded ?_
    let suffixQ : FI0 ≫ B0 ⟶ B0 :=
      qInv ≫ qHom ≫ fiHomB ≫ lambdaB
    let afterQ : FI0 ≫ B0 ⟶ B0 :=
      fiHomB ≫ lambdaB
    let tailP : X4 ⟶ B0 := kTail ≫ suffixQ
    let body0 : X2 ⟶ B0 :=
      kInvW ≫ aKInv ≫ pInv ≫ pHom ≫ expandedIdRight ≫ suffixQ
    let body1 : X2 ⟶ B0 :=
      kInvW ≫ aKInv ≫ pInv ≫ pHom ≫ kTail ≫ suffixQ
    let body2 : X2 ⟶ B0 :=
      kInvW ≫ aKInv ≫ tailP
    let body3 : X2 ⟶ B0 :=
      wKInv ≫ kInvB ≫ tailP
    let body4 : X2 ⟶ B0 :=
      wKInv ≫ afterK ≫ suffixQ
    let body5 : X2 ⟶ B0 :=
      wKInv ≫ afterK ≫ afterQ
    let body6 : X2 ⟶ B0 :=
      wKInv ≫ identB ≫ lambdaB
    let body7 : X2 ⟶ B0 :=
      identW ≫ lambdaW ≫ kappaF.inv
    have eExpandTail :
        expandedIdRight ≫ suffixQ = kTail ≫ suffixQ :=
      congrArg (fun z : X4 ⟶ (FI0 ≫ B0) => z ≫ suffixQ)
        eExpandRight
    have eBody01 : body0 = body1 := by
      dsimp only [body0, body1]
      exact congrArg
        (fun z : X4 ⟶ B0 =>
          kInvW ≫ aKInv ≫ pInv ≫ pHom ≫ z) eExpandTail
    have ePTail : pInv ≫ pHom ≫ tailP = tailP :=
      (HC.assoc pInv pHom tailP).symm.trans
        ((congrArg (fun z : X4 ⟶ X4 => z ≫ tailP) eP).trans
          (HC.id_comp tailP))
    have eBody12 : body1 = body2 := by
      dsimp only [body1, body2, tailP]
      exact congrArg
        (fun z : X4 ⟶ B0 => kInvW ≫ aKInv ≫ z) ePTail
    have eExchangeTail :
        kInvW ≫ aKInv ≫ tailP =
          wKInv ≫ kInvB ≫ tailP :=
      (HC.assoc kInvW aKInv tailP).symm.trans
        ((congrArg (fun z : X2 ⟶ X4 => z ≫ tailP)
          eExchangeKappa).trans
          (HC.assoc wKInv kInvB tailP))
    have eBody23 : body2 = body3 := by
      dsimp only [body2, body3]
      exact eExchangeTail
    have eInsertId :
        kInvB ≫ kTail = kInvB ≫ 𝟙 X4 ≫ kTail :=
      congrArg (fun z : X4 ⟶ (FI0 ≫ B0) => kInvB ≫ z)
        eDropId.symm
    have eKappaDirect : kInvB ≫ kTail = afterK :=
      eInsertId.trans eKappaTail
    have eKappaSuffix :
        kInvB ≫ kTail ≫ suffixQ = afterK ≫ suffixQ :=
      (HC.assoc kInvB kTail suffixQ).symm.trans
        (congrArg
          (fun z : (WId ≫ B0) ⟶ (FI0 ≫ B0) => z ≫ suffixQ)
          eKappaDirect)
    have eBody34 : body3 = body4 := by
      dsimp only [body3, body4, tailP]
      exact congrArg
        (fun z : (WId ≫ B0) ⟶ B0 => wKInv ≫ z)
        eKappaSuffix
    have eQSuffix : suffixQ = afterQ := by
      dsimp only [suffixQ, afterQ]
      exact (HC.assoc qInv qHom (fiHomB ≫ lambdaB)).symm.trans
        ((congrArg
          (fun z : (FI0 ≫ B0) ⟶ (FI0 ≫ B0) =>
            z ≫ fiHomB ≫ lambdaB) eQ).trans
          (HC.id_comp (fiHomB ≫ lambdaB)))
    have eBody45 : body4 = body5 := by
      dsimp only [body4, body5]
      exact congrArg
        (fun z : (FI0 ≫ B0) ⟶ B0 => wKInv ≫ afterK ≫ z)
        eQSuffix
    have eFITail : fiInvB ≫ fiHomB ≫ lambdaB = lambdaB :=
      (HC.assoc fiInvB fiHomB lambdaB).symm.trans
        ((congrArg
          (fun z : (𝟙 (F.obj sigmaC) ≫ B0) ⟶
              (𝟙 (F.obj sigmaC) ≫ B0) => z ≫ lambdaB) eFI).trans
          (HC.id_comp lambdaB))
    have eFIContext :
        afterK ≫ afterQ = identB ≫ lambdaB := by
      dsimp only [afterK, afterQ]
      exact (HC.assoc identB fiInvB (fiHomB ≫ lambdaB)).trans
        (congrArg
          (fun z : (𝟙 (F.obj sigmaC) ≫ B0) ⟶ B0 => identB ≫ z)
          eFITail)
    have eBody56 : body5 = body6 := by
      dsimp only [body5, body6]
      exact congrArg
        (fun z : (WId ≫ B0) ⟶ B0 => wKInv ≫ z)
        eFIContext
    have eFinalTail :
        wKInv ≫ identB ≫ lambdaB =
          identW ≫ lambdaW ≫ kappaF.inv :=
      (HC.assoc wKInv identB lambdaB).symm.trans
        ((congrArg
          (fun z : X2 ⟶ (𝟙 (F.obj sigmaC) ≫ B0) =>
            z ≫ lambdaB) eExchangeIdent).trans
          ((HC.assoc identW idKInv lambdaB).trans
            (congrArg
              (fun z : (𝟙 (F.obj sigmaC) ≫ Wf) ⟶ B0 => identW ≫ z)
              eUnitor)))
    have eBody67 : body6 = body7 := by
      dsimp only [body6, body7]
      exact eFinalTail
    have eBody : body0 = body7 :=
      eBody01.trans (eBody12.trans (eBody23.trans
        (eBody34.trans (eBody45.trans (eBody56.trans eBody67)))))
    have ePrefix1 : prefix1 ≫ body0 = prefix1 ≫ body7 :=
      congrArg (fun z : X2 ⟶ B0 => prefix1 ≫ z) eBody
    have eWhole :
        prefix0 ≫ prefix1 ≫ body0 =
          prefix0 ≫ prefix1 ≫ body7 :=
      congrArg (fun z : X1 ⟶ B0 => prefix0 ≫ z) ePrefix1
    change
      prefix0 ≫ prefix1 ≫ body0 =
        prefix0 ≫ prefix1 ≫ body7
    exact eWhole
  apply (localMapFullyFaithful hF c d).map_injective
  change F.map₂ (G.map₂ (λ_ f).hom) =
    F.map₂ ((inversePrelaxMapCompIso hF (𝟙 c) f).hom ≫
      ((inversePrelaxMapIdIso hF c).hom ▷ G.map f) ≫
        (λ_ (G.map f)).hom)
  rw [PrelaxFunctor.map₂_comp]
  rw [hTailCtx]
  rw [hCompImage, hWhisker, hIdImage]
  change F.map₂ (G.map₂ (λ_ f).hom) = imageGrouped
  rw [hPaste]
  rw [hExpand]
  rw [hCollapsed]
  have hKappaCancel :
      F.map₂ (G.map₂ (λ_ f).hom) =
        (kappaIdF.hom ≫ WLambda) ≫ kappaF.inv :=
    (Iso.eq_comp_inv kappaF).2 hKappa
  have hWCtx :
      (kappaIdF.hom ≫ WLambda) ≫ kappaF.inv =
        (kappaIdF.hom ≫
          (omega.hom ≫ (ident.hom ▷ Wf) ≫ (λ_ Wf).hom)) ≫
            kappaF.inv :=
    congrArg (fun z => (kappaIdF.hom ≫ z) ≫ kappaF.inv) hW
  let x0 := kappaIdF.hom
  let x1 := omega.hom
  let x2 := ident.hom ▷ Wf
  let x3 := (λ_ Wf).hom
  let x4 := kappaF.inv
  have hAssocFinal :
      (x0 ≫ (x1 ≫ x2 ≫ x3)) ≫ x4 =
        x0 ≫ x1 ≫ x2 ≫ x3 ≫ x4 := by
    calc
      (x0 ≫ (x1 ≫ (x2 ≫ x3))) ≫ x4 =
          x0 ≫ ((x1 ≫ (x2 ≫ x3)) ≫ x4) :=
        Category.assoc x0 (x1 ≫ (x2 ≫ x3)) x4
      _ = x0 ≫ (x1 ≫ ((x2 ≫ x3) ≫ x4)) :=
        congrArg (fun z => x0 ≫ z)
          (Category.assoc x1 (x2 ≫ x3) x4)
      _ = x0 ≫ (x1 ≫ (x2 ≫ (x3 ≫ x4))) :=
        congrArg (fun z => x0 ≫ (x1 ≫ z))
          (Category.assoc x2 x3 x4)
  exact hKappaCancel.trans (hWCtx.trans hAssocFinal)

/-- The chosen lifted comparisons satisfy the right-unit law before they are
packaged into an oplax or pseudofunctor. -/
theorem inversePrelaxMapIdIso_rightUnitor (hF : F.IsBiequivalence)
    {c d : C} (f : c ⟶ d) :
    (inversePrelax hF).map₂ (ρ_ f).hom =
      (inversePrelaxMapCompIso hF f (𝟙 d)).hom ≫
        (inversePrelax hF).map f ◁
          (inversePrelaxMapIdIso hF d).hom ≫
        (ρ_ ((inversePrelax hF).map f)).hom := by
  let G := inversePrelax hF
  let Wf := (homTransport hF c d).obj f
  let Wid := (homTransport hF d d).obj (𝟙 d)
  let Wρ := (homTransport hF c d).map (ρ_ f).hom
  let WI := homTransportMapIdIso hF d
  let κf := inversePrelaxMapIso hF f
  let κid := inversePrelaxMapIso hF (𝟙 d)
  let κfId := inversePrelaxMapIso hF (f ≫ 𝟙 d)
  let Ω := homTransportMapCompIso hF f (𝟙 d)
  let GId := inversePrelaxMapIdIso hF d
  let I := inversePrelaxMapIdImageIso hF d
  let M := inversePrelaxMapCompImageIso hF f (𝟙 d)
  let P := F.mapComp (G.map f) (G.map (𝟙 d))
  let Q := F.mapComp (G.map f) (𝟙 (G.obj d))
  let FI := F.mapId (G.obj d)
  have hκρ :
      F.map₂ (G.map₂ (ρ_ f).hom) =
        (κfId.hom ≫ Wρ) ≫ κf.inv := by
    have hNat := inversePrelaxMapIso_naturality hF (ρ_ f).hom
    change F.map₂ (G.map₂ (ρ_ f).hom) ≫ κf.hom =
      κfId.hom ≫ Wρ at hNat
    exact (Iso.eq_comp_inv κf).2 hNat
  have hW := homTransportMapIdIso_rightUnitor hF f
  change Wρ =
    Ω.hom ≫ (Wf ◁ WI.hom) ≫ (ρ_ Wf).hom at hW
  have hLeft :
      F.map₂ (G.map₂ (ρ_ f).hom) =
        κfId.hom ≫ Ω.hom ≫
          (Wf ◁ WI.hom) ≫ (ρ_ Wf).hom ≫ κf.inv := by
    calc
      _ = (κfId.hom ≫ Wρ) ≫ κf.inv := hκρ
      _ = (κfId.hom ≫
          (Ω.hom ≫ (Wf ◁ WI.hom) ≫ (ρ_ Wf).hom)) ≫ κf.inv :=
        congrArg (fun z => (κfId.hom ≫ z) ≫ κf.inv) hW
      _ = _ := by
        let σc := objPreimage hF c
        let σd := objPreimage hF d
        let X0 : F.obj σc ⟶ F.obj σd :=
          F.map ((inversePrelax hF).map (f ≫ 𝟙 d))
        let X1 : F.obj σc ⟶ F.obj σd :=
          (homTransport hF c d).obj (f ≫ 𝟙 d)
        let X2 : F.obj σc ⟶ F.obj σd := Wf ≫ Wid
        let X3 : F.obj σc ⟶ F.obj σd :=
          Wf ≫ 𝟙 (F.obj σd)
        let X4 : F.obj σc ⟶ F.obj σd := Wf
        let X5 : F.obj σc ⟶ F.obj σd :=
          F.map ((inversePrelax hF).map f)
        let x0 : X0 ⟶ X1 := κfId.hom
        let x1 : X1 ⟶ X2 := Ω.hom
        let x2 : X2 ⟶ X3 := Wf ◁ WI.hom
        let x3 : X3 ⟶ X4 := (ρ_ Wf).hom
        let x4 : X4 ⟶ X5 := κf.inv
        change (x0 ≫ (x1 ≫ (x2 ≫ x3))) ≫ x4 =
          x0 ≫ (x1 ≫ (x2 ≫ (x3 ≫ x4)))
        calc
          _ = x0 ≫ ((x1 ≫ (x2 ≫ x3)) ≫ x4) :=
            Category.assoc _ _ _
          _ = x0 ≫ (x1 ≫ ((x2 ≫ x3) ≫ x4)) :=
            congrArg (fun z => x0 ≫ z)
              (Category.assoc x1 (x2 ≫ x3) x4)
          _ = _ :=
            congrArg (fun z => x0 ≫ (x1 ≫ z))
              (Category.assoc x2 x3 x4)
  have hIdImage :
      F.map₂ GId.hom =
        κid.hom ≫ WI.hom ≫ FI.inv := by
    have hIdMap := inversePrelaxMapIdIso_hom_map hF d
    change F.map₂ GId.hom = I.hom at hIdMap
    exact hIdMap.trans (inversePrelaxMapIdImageIso_hom hF d)
  have hFWhisker := F.map₂_whisker_left (G.map f) GId.hom
  change
    F.map₂ (G.map f ◁ GId.hom) =
      P.hom ≫
        (F.map (G.map f) ◁ F.map₂ GId.hom) ≫ Q.inv at hFWhisker
  have hFρ := F.map₂_right_unitor (G.map f)
  change
    F.map₂ (ρ_ (G.map f)).hom =
      Q.hom ≫ (F.map (G.map f) ◁ FI.hom) ≫
        (ρ_ (F.map (G.map f))).hom at hFρ
  have hCollapsed :
      (κf.inv ▷ Wid) ≫
          (F.map (G.map f) ◁ κid.inv) ≫
          P.inv ≫ F.map₂ (G.map f ◁ GId.hom) ≫
          F.map₂ (ρ_ (G.map f)).hom =
        (κf.inv ▷ Wid) ≫
          (F.map (G.map f) ◁ WI.hom) ≫
          (ρ_ (F.map (G.map f))).hom := by
    let σc := objPreimage hF c
    let σd := objPreimage hF d
    let A0 : F.obj σc ⟶ F.obj σd := F.map (G.map f)
    let B0 : F.obj σd ⟶ F.obj σd := F.map (G.map (𝟙 d))
    let D0 : F.obj σd ⟶ F.obj σd := F.map (𝟙 σd)
    let S0 : F.obj σc ⟶ F.obj σd := Wf ≫ Wid
    let S1 : F.obj σc ⟶ F.obj σd := A0 ≫ Wid
    let S2 : F.obj σc ⟶ F.obj σd := A0 ≫ B0
    let S3 : F.obj σc ⟶ F.obj σd :=
      F.map (G.map f ≫ G.map (𝟙 d))
    let S4 : F.obj σc ⟶ F.obj σd :=
      F.map (G.map f ≫ 𝟙 σd)
    let T0 : F.obj σc ⟶ F.obj σd := A0 ≫ D0
    let T1 : F.obj σc ⟶ F.obj σd := A0 ≫ 𝟙 (F.obj σd)
    let x0 : S0 ⟶ S1 := κf.inv ▷ Wid
    let x1 : S1 ⟶ S2 := A0 ◁ κid.inv
    let x2 : S2 ⟶ S3 := P.inv
    let x3 : S3 ⟶ S4 := F.map₂ (G.map f ◁ GId.hom)
    let x4 : S4 ⟶ A0 := F.map₂ (ρ_ (G.map f)).hom
    let pHom : S3 ⟶ S2 := P.hom
    let mappedId : B0 ⟶ D0 := F.map₂ GId.hom
    let wMappedId : S2 ⟶ T0 := A0 ◁ mappedId
    let qInv : T0 ⟶ S4 := Q.inv
    let qHom : S4 ⟶ T0 := Q.hom
    let wFI : T0 ⟶ T1 := A0 ◁ FI.hom
    let rhoA : T1 ⟶ A0 := (ρ_ A0).hom
    let expandedId : B0 ⟶ D0 :=
      κid.hom ≫ WI.hom ≫ FI.inv
    let wExpandedId : S2 ⟶ T0 := A0 ◁ expandedId
    let wWI : S1 ⟶ T1 := A0 ◁ WI.hom
    let wkHom : S2 ⟶ S1 := A0 ◁ κid.hom
    let wFIInv : T1 ⟶ T0 := A0 ◁ FI.inv
    have eWhisker : x3 = pHom ≫ wMappedId ≫ qInv := by
      change F.map₂ (G.map f ◁ GId.hom) =
        P.hom ≫ (F.map (G.map f) ◁ F.map₂ GId.hom) ≫ Q.inv
      exact hFWhisker
    have eRho : x4 = qHom ≫ wFI ≫ rhoA := by
      change F.map₂ (ρ_ (G.map f)).hom =
        Q.hom ≫ (F.map (G.map f) ◁ FI.hom) ≫
          (ρ_ (F.map (G.map f))).hom
      exact hFρ
    have eId : mappedId = expandedId := by
      change F.map₂ GId.hom =
        κid.hom ≫ WI.hom ≫ FI.inv
      exact hIdImage
    have eWhiskeredId : wMappedId = wExpandedId :=
      congrArg (fun z => A0 ◁ z) eId
    have eExpanded :
        wExpandedId = wkHom ≫ wWI ≫ wFIInv := by
      have eFirst :=
        Bicategory.whiskerLeft_comp A0 κid.hom
          (WI.hom ≫ FI.inv)
      have eSecond :=
        Bicategory.whiskerLeft_comp A0 WI.hom FI.inv
      exact eFirst.trans
        (congrArg (fun z => (A0 ◁ κid.hom) ≫ z) eSecond)
    have eP : x2 ≫ pHom = 𝟙 S2 := by
      exact P.inv_hom_id
    have eKappa : x1 ≫ wkHom = 𝟙 S1 := by
      exact Bicategory.whiskerLeft_inv_hom A0 κid
    have eQ : qInv ≫ qHom = 𝟙 T0 := by
      exact Q.inv_hom_id
    have eFI : wFIInv ≫ wFI = 𝟙 T1 := by
      exact Bicategory.whiskerLeft_inv_hom A0 FI
    let tailP : S2 ⟶ A0 :=
      wkHom ≫ wWI ≫ wFIInv ≫ qInv ≫ qHom ≫ wFI ≫ rhoA
    let tailKappa : S1 ⟶ A0 :=
      wWI ≫ wFIInv ≫ qInv ≫ qHom ≫ wFI ≫ rhoA
    let suffixQ : T0 ⟶ A0 := wFI ≫ rhoA
    have cancelP : x2 ≫ pHom ≫ tailP = tailP := by
      calc
        _ = (x2 ≫ pHom) ≫ tailP :=
          (Category.assoc x2 pHom tailP).symm
        _ = 𝟙 S2 ≫ tailP :=
          congrArg (fun z => z ≫ tailP) eP
        _ = _ := Category.id_comp tailP
    have cancelKappa : x1 ≫ wkHom ≫ tailKappa = tailKappa := by
      calc
        _ = (x1 ≫ wkHom) ≫ tailKappa :=
          (Category.assoc x1 wkHom tailKappa).symm
        _ = 𝟙 S1 ≫ tailKappa :=
          congrArg (fun z => z ≫ tailKappa) eKappa
        _ = _ := Category.id_comp tailKappa
    have cancelQ : qInv ≫ qHom ≫ suffixQ = suffixQ := by
      calc
        _ = (qInv ≫ qHom) ≫ suffixQ :=
          (Category.assoc qInv qHom suffixQ).symm
        _ = 𝟙 T0 ≫ suffixQ :=
          congrArg (fun z => z ≫ suffixQ) eQ
        _ = _ := Category.id_comp suffixQ
    have cancelFI : wFIInv ≫ wFI ≫ rhoA = rhoA := by
      calc
        _ = (wFIInv ≫ wFI) ≫ rhoA :=
          (Category.assoc wFIInv wFI rhoA).symm
        _ = 𝟙 T1 ≫ rhoA :=
          congrArg (fun z => z ≫ rhoA) eFI
        _ = _ := Category.id_comp rhoA
    change x0 ≫ x1 ≫ x2 ≫ x3 ≫ x4 =
      x0 ≫ wWI ≫ rhoA
    calc
      _ = x0 ≫ x1 ≫ x2 ≫
          (pHom ≫ wMappedId ≫ qInv) ≫ x4 :=
        congrArg (fun z => x0 ≫ x1 ≫ x2 ≫ z ≫ x4) eWhisker
      _ = x0 ≫ x1 ≫ x2 ≫
          (pHom ≫ wMappedId ≫ qInv) ≫
          (qHom ≫ wFI ≫ rhoA) :=
        congrArg
          (fun z => x0 ≫ x1 ≫ x2 ≫
            (pHom ≫ wMappedId ≫ qInv) ≫ z)
          eRho
      _ = x0 ≫ x1 ≫ x2 ≫
          (pHom ≫ wExpandedId ≫ qInv) ≫
          (qHom ≫ wFI ≫ rhoA) :=
        congrArg
          (fun z => x0 ≫ x1 ≫ x2 ≫
            (pHom ≫ z ≫ qInv) ≫
            (qHom ≫ wFI ≫ rhoA))
          eWhiskeredId
      _ = x0 ≫ x1 ≫ x2 ≫
          (pHom ≫ (wkHom ≫ wWI ≫ wFIInv) ≫ qInv) ≫
          (qHom ≫ wFI ≫ rhoA) :=
        congrArg
          (fun z => x0 ≫ x1 ≫ x2 ≫
            (pHom ≫ z ≫ qInv) ≫
            (qHom ≫ wFI ≫ rhoA))
          eExpanded
      _ = x0 ≫ x1 ≫ x2 ≫ pHom ≫ tailP := by
        dsimp only [tailP]
        simp only [Category.assoc]
      _ = x0 ≫ x1 ≫ tailP :=
        congrArg (fun z => x0 ≫ x1 ≫ z) cancelP
      _ = x0 ≫ x1 ≫ wkHom ≫ tailKappa := by
        rfl
      _ = x0 ≫ tailKappa :=
        congrArg (fun z => x0 ≫ z) cancelKappa
      _ = x0 ≫ wWI ≫ wFIInv ≫
          (qInv ≫ qHom ≫ suffixQ) := by
        rfl
      _ = x0 ≫ wWI ≫ wFIInv ≫ suffixQ :=
        congrArg (fun z => x0 ≫ wWI ≫ wFIInv ≫ z) cancelQ
      _ = x0 ≫ wWI ≫
          (wFIInv ≫ wFI ≫ rhoA) := by
        rfl
      _ = x0 ≫ wWI ≫ rhoA :=
        congrArg (fun z => x0 ≫ wWI ≫ z) cancelFI
  have hExchange :
      (κf.inv ▷ Wid) ≫
          (F.map (G.map f) ◁ WI.hom) =
        (Wf ◁ WI.hom) ≫
          (κf.inv ▷ 𝟙 (F.obj (objPreimage hF d))) :=
    (Bicategory.whisker_exchange κf.inv WI.hom).symm
  have hUnitor :
      (κf.inv ▷ 𝟙 (F.obj (objPreimage hF d))) ≫
          (ρ_ (F.map (G.map f))).hom =
        (ρ_ Wf).hom ≫ κf.inv :=
    Bicategory.rightUnitor_naturality κf.inv
  have hTail :
      (κf.inv ▷ Wid) ≫
          (F.map (G.map f) ◁ κid.inv) ≫
          P.inv ≫ F.map₂ (G.map f ◁ GId.hom) ≫
          F.map₂ (ρ_ (G.map f)).hom =
        (Wf ◁ WI.hom) ≫ (ρ_ Wf).hom ≫ κf.inv := by
    let σc := objPreimage hF c
    let σd := objPreimage hF d
    let A0 : F.obj σc ⟶ F.obj σd := F.map (G.map f)
    let S0 : F.obj σc ⟶ F.obj σd := Wf ≫ Wid
    let S1 : F.obj σc ⟶ F.obj σd := A0 ≫ Wid
    let WIdTarget : F.obj σc ⟶ F.obj σd :=
      Wf ≫ 𝟙 (F.obj σd)
    let AIdTarget : F.obj σc ⟶ F.obj σd :=
      A0 ≫ 𝟙 (F.obj σd)
    let y0 : S0 ⟶ S1 := κf.inv ▷ Wid
    let y1 : S1 ⟶ AIdTarget := A0 ◁ WI.hom
    let y2 : AIdTarget ⟶ A0 := (ρ_ A0).hom
    let z0 : S0 ⟶ WIdTarget := Wf ◁ WI.hom
    let z1 : WIdTarget ⟶ AIdTarget :=
      κf.inv ▷ 𝟙 (F.obj σd)
    let z2 : WIdTarget ⟶ Wf := (ρ_ Wf).hom
    let z3 : Wf ⟶ A0 := κf.inv
    have eCollapsed :
        (κf.inv ▷ Wid) ≫
            (F.map (G.map f) ◁ κid.inv) ≫
            P.inv ≫ F.map₂ (G.map f ◁ GId.hom) ≫
            F.map₂ (ρ_ (G.map f)).hom =
          y0 ≫ y1 ≫ y2 := by
      exact hCollapsed
    have eExchange : y0 ≫ y1 = z0 ≫ z1 := by
      exact hExchange
    have eUnitor : z1 ≫ y2 = z2 ≫ z3 := by
      exact hUnitor
    have hAssocToLeft :
        y0 ≫ (y1 ≫ y2) = (y0 ≫ y1) ≫ y2 :=
      (Category.assoc y0 y1 y2).symm
    have hSwapCtx :
        (y0 ≫ y1) ≫ y2 = (z0 ≫ z1) ≫ y2 :=
      congrArg (fun z => z ≫ y2) eExchange
    have hAssocToRight :
        (z0 ≫ z1) ≫ y2 = z0 ≫ (z1 ≫ y2) :=
      Category.assoc z0 z1 y2
    have hUnitorCtx :
        z0 ≫ (z1 ≫ y2) = z0 ≫ (z2 ≫ z3) :=
      congrArg (fun z => z0 ≫ z) eUnitor
    have hTypedTail :
        (κf.inv ▷ Wid) ≫
            (F.map (G.map f) ◁ κid.inv) ≫
            P.inv ≫ F.map₂ (G.map f ◁ GId.hom) ≫
            F.map₂ (ρ_ (G.map f)).hom =
          z0 ≫ (z2 ≫ z3) :=
      Eq.trans eCollapsed
        (Eq.trans hAssocToLeft
          (Eq.trans hSwapCtx
            (Eq.trans hAssocToRight hUnitorCtx)))
    exact hTypedTail
  have hRight :
      M.hom ≫ F.map₂ (G.map f ◁ GId.hom) ≫
          F.map₂ (ρ_ (G.map f)).hom =
        κfId.hom ≫ Ω.hom ≫
          (Wf ◁ WI.hom) ≫ (ρ_ Wf).hom ≫ κf.inv := by
    let σc := objPreimage hF c
    let σd := objPreimage hF d
    let A0 : F.obj σc ⟶ F.obj σd := F.map (G.map f)
    let B0 : F.obj σd ⟶ F.obj σd := F.map (G.map (𝟙 d))
    let X0 : F.obj σc ⟶ F.obj σd :=
      F.map (G.map (f ≫ 𝟙 d))
    let X1 : F.obj σc ⟶ F.obj σd :=
      (homTransport hF c d).obj (f ≫ 𝟙 d)
    let X2 : F.obj σc ⟶ F.obj σd := Wf ≫ Wid
    let X3 : F.obj σc ⟶ F.obj σd := A0 ≫ Wid
    let X4 : F.obj σc ⟶ F.obj σd := A0 ≫ B0
    let X5 : F.obj σc ⟶ F.obj σd :=
      F.map (G.map f ≫ G.map (𝟙 d))
    let X6 : F.obj σc ⟶ F.obj σd :=
      F.map (G.map f ≫ 𝟙 σd)
    let X7 : F.obj σc ⟶ F.obj σd := A0
    let Y0 : F.obj σc ⟶ F.obj σd :=
      Wf ≫ 𝟙 (F.obj σd)
    let a0 : X0 ⟶ X1 := κfId.hom
    let a1 : X1 ⟶ X2 := Ω.hom
    let a2 : X2 ⟶ X3 := κf.inv ▷ Wid
    let a3 : X3 ⟶ X4 := A0 ◁ κid.inv
    let a4 : X4 ⟶ X5 := P.inv
    let a5 : X5 ⟶ X6 := F.map₂ (G.map f ◁ GId.hom)
    let a6 : X6 ⟶ X7 := F.map₂ (ρ_ (G.map f)).hom
    let b0 : X2 ⟶ Y0 := Wf ◁ WI.hom
    let b1 : Y0 ⟶ Wf := (ρ_ Wf).hom
    let b2 : Wf ⟶ X7 := κf.inv
    let preA : X2 ⟶ X5 := a2 ≫ (a3 ≫ a4)
    let postA : X5 ⟶ X7 := a5 ≫ a6
    let tailA : X2 ⟶ X7 := a2 ≫ (a3 ≫ (a4 ≫ postA))
    let tailB : X2 ⟶ X7 := b0 ≫ (b1 ≫ b2)
    have eImage : M.hom = a0 ≫ (a1 ≫ preA) := by
      exact inversePrelaxMapCompImageIso_hom hF f (𝟙 d)
    have eExpanded :
        M.hom ≫ a5 ≫ a6 =
          (a0 ≫ (a1 ≫ preA)) ≫ postA :=
      congrArg (fun z => z ≫ postA) eImage
    have hPrePost : preA ≫ postA = tailA := by
      calc
        _ = a2 ≫ ((a3 ≫ a4) ≫ postA) :=
          Category.assoc a2 (a3 ≫ a4) postA
        _ = a2 ≫ (a3 ≫ (a4 ≫ postA)) :=
          congrArg (fun z => a2 ≫ z)
            (Category.assoc a3 a4 postA)
        _ = _ := rfl
    have hGroup :
        (a0 ≫ (a1 ≫ preA)) ≫ postA =
          (a0 ≫ a1) ≫ tailA := by
      calc
        _ = a0 ≫ ((a1 ≫ preA) ≫ postA) :=
          Category.assoc a0 (a1 ≫ preA) postA
        _ = a0 ≫ (a1 ≫ (preA ≫ postA)) :=
          congrArg (fun z => a0 ≫ z)
            (Category.assoc a1 preA postA)
        _ = a0 ≫ (a1 ≫ tailA) :=
          congrArg (fun z => a0 ≫ (a1 ≫ z)) hPrePost
        _ = (a0 ≫ a1) ≫ tailA :=
          (Category.assoc a0 a1 tailA).symm
    have eTail : tailA = tailB := by
      exact hTail
    have hTailCtx :
        (a0 ≫ a1) ≫ tailA = (a0 ≫ a1) ≫ tailB :=
      congrArg (fun z => (a0 ≫ a1) ≫ z) eTail
    have hFinalAssoc :
        (a0 ≫ a1) ≫ tailB = a0 ≫ (a1 ≫ tailB) :=
      Category.assoc a0 a1 tailB
    have hPrefixTailEq :
        M.hom ≫ a5 ≫ a6 = a0 ≫ (a1 ≫ tailB) :=
      Eq.trans eExpanded
        (Eq.trans hGroup
          (Eq.trans hTailCtx hFinalAssoc))
    exact hPrefixTailEq
  apply (localMapFullyFaithful hF c d).map_injective
  let σc := objPreimage hF c
  let σd := objPreimage hF d
  let Gf0 : σc ⟶ σd := G.map f
  let Gid0 : σd ⟶ σd := G.map (𝟙 d)
  let Gcomp0 : σc ⟶ σd := G.map (f ≫ 𝟙 d)
  let mCell :
      Gcomp0 ⟶ Gf0 ≫ Gid0 :=
    (inversePrelaxMapCompIso hF f (𝟙 d)).hom
  let iCell :
      Gf0 ≫ Gid0 ⟶ Gf0 ≫ 𝟙 σd :=
    Gf0 ◁ GId.hom
  let rCell : Gf0 ≫ 𝟙 σd ⟶ Gf0 :=
    (ρ_ Gf0).hom
  let tailCell : Gf0 ≫ Gid0 ⟶ Gf0 :=
    iCell ≫ rCell
  change F.map₂ (G.map₂ (ρ_ f).hom) =
    F.map₂ (mCell ≫ tailCell)
  have hMapWhole :
      F.map₂ (mCell ≫ tailCell) =
        F.map₂ mCell ≫ F.map₂ tailCell :=
    F.toPrelaxFunctor.map₂_comp mCell tailCell
  have hMapTail :
      F.map₂ tailCell =
        F.map₂ iCell ≫ F.map₂ rCell := by
    exact F.toPrelaxFunctor.map₂_comp iCell rCell
  have hMapM := inversePrelaxMapCompIso_hom_map hF f (𝟙 d)
  change F.map₂ mCell = M.hom at hMapM
  have eReplaceM :
      F.map₂ mCell ≫ F.map₂ tailCell =
        M.hom ≫ F.map₂ tailCell :=
    congrArg (fun z => z ≫ F.map₂ tailCell) hMapM
  have eReplaceTail :
      M.hom ≫ F.map₂ tailCell =
        M.hom ≫ (F.map₂ iCell ≫ F.map₂ rCell) :=
    congrArg (fun z => M.hom ≫ z) hMapTail
  have hExpanded :
      F.map₂ (mCell ≫ tailCell) =
        M.hom ≫ F.map₂ iCell ≫ F.map₂ rCell := by
    exact Eq.trans hMapWhole (Eq.trans eReplaceM eReplaceTail)
  exact (hLeft.trans hRight.symm).trans hExpanded.symm

end CategoryTheory.Pseudofunctor.IsBiequivalence
