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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Counit.Naturality
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Identity compatibility of the chosen inverse counit

The composite source identity cap is the actual image of the chosen inverse identity
comparison followed by F.mapId. Its counit identity equation keeps that whole cap and uses
the genuine left triangle of the chosen object equivalence.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-!
## Identity compatibility
-/

/-- The identity comparison of the prospective composite carrier, stated
without assuming that the chosen prelax carrier has already been packaged as
a pseudofunctor. -/
noncomputable def inverseCounitCompositeMapIdIso
    (hF : F.IsBiequivalence) (c : C) :
    F.map ((inversePrelax hF).map (𝟙 c)) ≅
      𝟙 (F.obj (objPreimage hF c)) :=
  F.map₂Iso (inversePrelaxMapIdIso hF c) ≪≫
    F.mapId (objPreimage hF c)

/-- Hom word of the prospective composite identity comparison. -/
@[simp]
theorem inverseCounitCompositeMapIdIso_hom
    (hF : F.IsBiequivalence) (c : C) :
    (inverseCounitCompositeMapIdIso hF c).hom =
      F.map₂ (inversePrelaxMapIdIso hF c).hom ≫
        (F.mapId (objPreimage hF c)).hom :=
  rfl

/-- After the genuine `F.mapId` inverse/hom cancellation, the complete
composite identity cap is exactly the local comparison followed by the
right-associated transport identity cap. -/
theorem inverseCounitCompositeMapIdIso_hom_eq
    (hF : F.IsBiequivalence) (c : C) :
    (inverseCounitCompositeMapIdIso hF c).hom =
      (inversePrelaxMapIso hF (𝟙 c)).hom ≫
        (homTransportMapIdIso hF c).hom := by
  let G := inversePrelax hF
  let σ := objPreimage hF c
  let source : F.obj σ ⟶ F.obj σ := F.map (G.map (𝟙 c))
  let mappedIdentity : F.obj σ ⟶ F.obj σ := F.map (𝟙 σ)
  let identity : F.obj σ ⟶ F.obj σ := 𝟙 (F.obj σ)
  let targetHom : Type v₂ := F.obj σ ⟶ F.obj σ
  let targetCategory : Category.{w₂} targetHom := inferInstance
  let liftMap : source ⟶ mappedIdentity :=
    F.map₂ (inversePrelaxMapIdIso hF c).hom
  let mapIdInv : identity ⟶ mappedIdentity := (F.mapId σ).inv
  let mapIdHom : mappedIdentity ⟶ identity := (F.mapId σ).hom
  let kappa : source ⟶ (homTransport hF c c).obj (𝟙 c) :=
    (inversePrelaxMapIso hF (𝟙 c)).hom
  let transportCap : (homTransport hF c c).obj (𝟙 c) ⟶ identity :=
    (homTransportMapIdIso hF c).hom
  have hMap := inversePrelaxMapIdIso_hom_map hF c
  change liftMap = (inversePrelaxMapIdImageIso hF c).hom at hMap
  have hImage := inversePrelaxMapIdImageIso_hom hF c
  change (inversePrelaxMapIdImageIso hF c).hom =
    kappa ≫ transportCap ≫ mapIdInv at hImage
  have hLift : liftMap = kappa ≫ transportCap ≫ mapIdInv :=
    hMap.trans hImage
  have hComposite := inverseCounitCompositeMapIdIso_hom hF c
  change (inverseCounitCompositeMapIdIso hF c).hom =
    liftMap ≫ mapIdHom at hComposite
  have hSubstitute :
      liftMap ≫ mapIdHom =
        (kappa ≫ (transportCap ≫ mapIdInv)) ≫ mapIdHom :=
    congrArg (fun z : source ⟶ mappedIdentity => z ≫ mapIdHom) hLift
  have hAssociate :
      (kappa ≫ (transportCap ≫ mapIdInv)) ≫ mapIdHom =
        kappa ≫ ((transportCap ≫ mapIdInv) ≫ mapIdHom) :=
    @Category.assoc targetHom targetCategory _ _ _ _
      kappa (transportCap ≫ mapIdInv) mapIdHom
  have hTailAssociate :
      (transportCap ≫ mapIdInv) ≫ mapIdHom =
        transportCap ≫ (mapIdInv ≫ mapIdHom) :=
    @Category.assoc targetHom targetCategory _ _ _ _
      transportCap mapIdInv mapIdHom
  have hTailCancel :
      transportCap ≫ (mapIdInv ≫ mapIdHom) =
        transportCap ≫ 𝟙 identity :=
    congrArg (fun z : identity ⟶ identity => transportCap ≫ z)
      (F.mapId σ).inv_hom_id
  have hTailFinish : transportCap ≫ 𝟙 identity = transportCap :=
    targetCategory.comp_id transportCap
  have hTail : (transportCap ≫ mapIdInv) ≫ mapIdHom = transportCap :=
    hTailAssociate.trans (hTailCancel.trans hTailFinish)
  have hWhisker :
      kappa ≫ ((transportCap ≫ mapIdInv) ≫ mapIdHom) =
        kappa ≫ transportCap :=
    congrArg
      (fun z : (homTransport hF c c).obj (𝟙 c) ⟶ identity => kappa ≫ z)
      hTail
  exact hComposite.trans (hSubstitute.trans (hAssociate.trans hWhisker))

/-- Normalized identity equation for the prospective counit StrongTrans.

The target identity pseudofunctor has a reflexive `mapId` cap; the exact
field-shaped equation below records its whiskering explicitly.  This theorem
does not replace an arbitrary target cap by an identity. -/
theorem inverseCounitNaturalityIso_identity
    (hF : F.IsBiequivalence) (c : C) :
    (inverseCounitNaturalityIso hF (𝟙 c)).hom =
      ((inverseCounitCompositeMapIdIso hF c).hom ▷
          (objObjPreimageEquivalence hF c).hom) ≫
        (λ_ (objObjPreimageEquivalence hF c).hom).hom ≫
        (ρ_ (objObjPreimageEquivalence hF c).hom).inv := by
  let σ := objPreimage hF c
  let E : C := F.obj σ
  let e : Bicategory.Equivalence E c := objObjPreimageEquivalence hF c
  let l : E ⟶ c := e.hom
  let r : c ⟶ E := e.inv
  let endE : Type v₂ := E ⟶ E
  let endECategory : Category.{w₂} endE := inferInstance
  let endC : Type v₂ := c ⟶ c
  let endCCategory : Category.{w₂} endC := inferInstance
  let homEC : Type v₂ := E ⟶ c
  let homECCategory : Category.{w₂} homEC := inferInstance
  let source : endE := F.map ((inversePrelax hF).map (𝟙 c))
  let W : endE := l ≫ (𝟙 c ≫ r)
  let κ : @Iso endE endECategory source W :=
    inversePrelaxMapIso hF (𝟙 c)
  let WI : @Iso endE endECategory W (𝟙 E) := homTransportMapIdIso hF c
  let U : @Iso endE endECategory source (𝟙 E) :=
    inverseCounitCompositeMapIdIso hF c
  let N : @Iso homEC homECCategory (source ≫ l) (l ≫ 𝟙 c) :=
    inverseCounitNaturalityIso hF (𝟙 c)
  let ηr : (𝟙 c ≫ r) ⟶ r := (λ_ r).hom
  let ε : (r ≫ l) ⟶ 𝟙 c := e.counit.hom
  let aHead : (l ≫ (𝟙 c ≫ r)) ≫ l ⟶ l ≫ ((𝟙 c ≫ r) ≫ l) :=
    (α_ l (𝟙 c ≫ r) l).hom
  let a₀ : (𝟙 c ≫ r) ≫ l ⟶ 𝟙 c ≫ (r ≫ l) :=
    (α_ (𝟙 c) r l).hom
  let a₁ : 𝟙 c ≫ (r ≫ l) ⟶ 𝟙 c ≫ 𝟙 c := 𝟙 c ◁ ε
  let a₂ : 𝟙 c ≫ 𝟙 c ⟶ 𝟙 c := (ρ_ (𝟙 c)).hom
  let rawTail : (𝟙 c ≫ r) ≫ l ⟶ 𝟙 c := a₀ ≫ a₁ ≫ a₂
  let L : endC ⥤ homEC := Bicategory.precomp c l
  let R : endE ⥤ homEC := Bicategory.postcomp E l
  let J : (l ≫ (𝟙 c ≫ r)) ≫ l ⟶ l ≫ 𝟙 c :=
    aHead ≫ L.map a₀ ≫ L.map a₁ ≫ L.map a₂
  have hN : N.hom = (κ.hom ▷ l) ≫ J := by
    have h := inverseCounitNaturalityIso_hom hF (𝟙 c)
    change N.hom = (κ.hom ▷ l) ≫ J at h
    exact h
  let unitWh : @Iso homEC homECCategory (𝟙 E ≫ l) ((l ≫ r) ≫ l) :=
    whiskerRightIso e.unit l
  let triangleCore : (l ≫ r) ≫ l ⟶ l ≫ 𝟙 c :=
    (α_ l r l).hom ≫ l ◁ ε
  let identityTail : 𝟙 E ≫ l ⟶ l ≫ 𝟙 c :=
    (λ_ l).hom ≫ (ρ_ l).inv
  have hTriangleActual :
      leftZigzag e.unit.hom e.counit.hom = identityTail :=
    e.left_triangle_hom
  -- Only the structural bridge between these two actual triangle cells is normalized.
  have hTriangleWord :
      leftZigzag e.unit.hom e.counit.hom = unitWh.hom ≫ triangleCore := by
    have hStructural (l₀ : E ⟶ c) (r₀ : c ⟶ E)
        (η : 𝟙 E ⟶ l₀ ≫ r₀) (θ : r₀ ≫ l₀ ⟶ 𝟙 c) :
        (η ▷ l₀) ⊗≫ (l₀ ◁ θ) =
          (η ▷ l₀) ≫ (α_ l₀ r₀ l₀).hom ≫ (l₀ ◁ θ) := by
      bicategory
    have hUnitWh : unitWh.hom = e.unit.hom ▷ l := by
      rfl
    have hLiteral :
        (e.unit.hom ▷ l) ⊗≫ (l ◁ ε) =
          (e.unit.hom ▷ l) ≫ triangleCore :=
      hStructural l r e.unit.hom ε
    have hRight :
        (e.unit.hom ▷ l) ≫ triangleCore = unitWh.hom ≫ triangleCore :=
      congrArg
        (fun z : (𝟙 E ≫ l) ⟶ ((l ≫ r) ≫ l) => z ≫ triangleCore)
        hUnitWh.symm
    change (e.unit.hom ▷ l) ⊗≫ (l ◁ ε) = unitWh.hom ≫ triangleCore
    exact hLiteral.trans hRight
  have hTriangle : unitWh.hom ≫ triangleCore = identityTail :=
    hTriangleWord.symm.trans hTriangleActual
  have hCore : triangleCore = unitWh.inv ≫ identityTail :=
    (Iso.eq_inv_comp unitWh).mpr hTriangle
  have hUnits : a₂ = (λ_ (𝟙 c)).hom :=
    (Bicategory.unitors_equal (a := c)).symm
  have hNat : a₁ ≫ a₂ = (λ_ (r ≫ l)).hom ≫ ε := by
    have hReplace :
        a₁ ≫ a₂ = a₁ ≫ (λ_ (𝟙 c)).hom :=
      congrArg (fun z => a₁ ≫ z) hUnits
    exact hReplace.trans (Bicategory.leftUnitor_naturality ε)
  have hUnitRight :
      a₀ ≫ (λ_ (r ≫ l)).hom = ηr ▷ l :=
    (Bicategory.leftUnitor_whiskerRight r l).symm
  have hRawTail : rawTail = (ηr ▷ l) ≫ ε := by
    have hReplace :
        rawTail = a₀ ≫ ((λ_ (r ≫ l)).hom ≫ ε) :=
      congrArg (fun z => a₀ ≫ z) hNat
    have hGroup :
        a₀ ≫ ((λ_ (r ≫ l)).hom ≫ ε) =
          (a₀ ≫ (λ_ (r ≫ l)).hom) ≫ ε :=
      (@Category.assoc endC endCCategory _ _ _ _
        a₀ (λ_ (r ≫ l)).hom ε).symm
    have hReplaceUnit :
        (a₀ ≫ (λ_ (r ≫ l)).hom) ≫ ε = (ηr ▷ l) ≫ ε :=
      congrArg (fun z => z ≫ ε) hUnitRight
    exact hReplace.trans (hGroup.trans hReplaceUnit)
  have hMapTail :
      L.map rawTail = L.map a₀ ≫ L.map a₁ ≫ L.map a₂ :=
    (L.map_comp a₀ (a₁ ≫ a₂)).trans
      (congrArg (fun z => L.map a₀ ≫ z) (L.map_comp a₁ a₂))
  have hJFold : J = aHead ≫ L.map rawTail :=
    congrArg (fun z => aHead ≫ z) hMapTail.symm
  have hLiftTail : L.map rawTail = L.map ((ηr ▷ l) ≫ ε) :=
    congrArg L.map hRawTail
  have hLiftSplit :
      L.map ((ηr ▷ l) ≫ ε) = L.map (ηr ▷ l) ≫ L.map ε :=
    L.map_comp (ηr ▷ l) ε
  have hJTail : J = aHead ≫ (L.map (ηr ▷ l) ≫ L.map ε) :=
    hJFold.trans
      (congrArg (fun z => aHead ≫ z) (hLiftTail.trans hLiftSplit))
  let a : (l ≫ (𝟙 c ≫ r)) ≫ l ⟶ (l ≫ r) ≫ l :=
    (l ◁ ηr) ▷ l
  have hAssoc :
      aHead ≫ L.map (ηr ▷ l) = a ≫ (α_ l r l).hom :=
    (Bicategory.associator_naturality_middle l ηr l).symm
  have hJGroup :
      aHead ≫ (L.map (ηr ▷ l) ≫ L.map ε) =
        (aHead ≫ L.map (ηr ▷ l)) ≫ L.map ε :=
    (@Category.assoc homEC homECCategory _ _ _ _
      aHead (L.map (ηr ▷ l)) (L.map ε)).symm
  have hAssocContext :
      (aHead ≫ L.map (ηr ▷ l)) ≫ L.map ε =
        (a ≫ (α_ l r l).hom) ≫ L.map ε :=
    congrArg (fun z => z ≫ L.map ε) hAssoc
  have hTriangleGroup :
      (a ≫ (α_ l r l).hom) ≫ L.map ε = a ≫ triangleCore :=
    @Category.assoc homEC homECCategory _ _ _ _
      a (α_ l r l).hom (L.map ε)
  have hJCore : J = a ≫ triangleCore :=
    hJTail.trans (hJGroup.trans (hAssocContext.trans hTriangleGroup))
  have hWI : WI.hom = (l ◁ ηr) ≫ e.unit.inv := by
    have h := homTransportMapIdIso_hom hF c
    change WI.hom = (l ◁ ηr) ≫ e.unit.inv at h
    exact h
  have hWIPoint : WI.hom ▷ l = a ≫ unitWh.inv :=
    (congrArg R.map hWI).trans (R.map_comp (l ◁ ηr) e.unit.inv)
  have hJTriangle : J = a ≫ (unitWh.inv ≫ identityTail) :=
    hJCore.trans (congrArg (fun z => a ≫ z) hCore)
  have hJTriangleGroup :
      a ≫ (unitWh.inv ≫ identityTail) = (a ≫ unitWh.inv) ≫ identityTail :=
    (@Category.assoc homEC homECCategory _ _ _ _
      a unitWh.inv identityTail).symm
  have hJTransport :
      (a ≫ unitWh.inv) ≫ identityTail = (WI.hom ▷ l) ≫ identityTail :=
    congrArg (fun z => z ≫ identityTail) hWIPoint.symm
  have hJ : J = (WI.hom ▷ l) ≫ identityTail :=
    hJTriangle.trans (hJTriangleGroup.trans hJTransport)
  have hCap : U.hom = κ.hom ≫ WI.hom :=
    inverseCounitCompositeMapIdIso_hom_eq hF c
  have hCapPoint : U.hom ▷ l = (κ.hom ▷ l) ≫ (WI.hom ▷ l) :=
    (congrArg R.map hCap).trans (R.map_comp κ.hom WI.hom)
  have hReplaceJ :
      (κ.hom ▷ l) ≫ J = (κ.hom ▷ l) ≫ ((WI.hom ▷ l) ≫ identityTail) :=
    congrArg (fun z => (κ.hom ▷ l) ≫ z) hJ
  have hCapGroup :
      (κ.hom ▷ l) ≫ ((WI.hom ▷ l) ≫ identityTail) =
        ((κ.hom ▷ l) ≫ (WI.hom ▷ l)) ≫ identityTail :=
    (@Category.assoc homEC homECCategory _ _ _ _
      (κ.hom ▷ l) (WI.hom ▷ l) identityTail).symm
  have hCapFinish :
      ((κ.hom ▷ l) ≫ (WI.hom ▷ l)) ≫ identityTail =
        (U.hom ▷ l) ≫ identityTail :=
    congrArg (fun z => z ≫ identityTail) hCapPoint.symm
  change N.hom = (U.hom ▷ l) ≫ identityTail
  exact hN.trans (hReplaceJ.trans (hCapGroup.trans hCapFinish))

/-- The same identity equation in the exact native StrongTrans field shape.
The only simplification is `whiskerLeft_id` for the reflexive identity-
pseudofunctor cap. -/
theorem inverseCounitNaturalityIso_identity_field
    (hF : F.IsBiequivalence) (c : C) :
    (inverseCounitNaturalityIso hF (𝟙 c)).hom ≫
        (objObjPreimageEquivalence hF c).hom ◁
          ((Pseudofunctor.id C).mapId c).hom =
      ((inverseCounitCompositeMapIdIso hF c).hom ▷
          (objObjPreimageEquivalence hF c).hom) ≫
        (λ_ (objObjPreimageEquivalence hF c).hom).hom ≫
        (ρ_ (objObjPreimageEquivalence hF c).hom).inv := by
  let targetHom : Type v₂ := F.obj (objPreimage hF c) ⟶ c
  let targetCategory : Category.{w₂} targetHom := inferInstance
  have hRightIdentity :
      (inverseCounitNaturalityIso hF (𝟙 c)).hom ≫
          𝟙 ((objObjPreimageEquivalence hF c).hom ≫ 𝟙 c) =
        (inverseCounitNaturalityIso hF (𝟙 c)).hom :=
    @Category.comp_id targetHom targetCategory _ _
      (inverseCounitNaturalityIso hF (𝟙 c)).hom
  change
    (inverseCounitNaturalityIso hF (𝟙 c)).hom ≫
        (objObjPreimageEquivalence hF c).hom ◁ 𝟙 (𝟙 c) = _
  rw [Bicategory.whiskerLeft_id]
  exact hRightIdentity.trans (inverseCounitNaturalityIso_identity hF c)

end CategoryTheory.Pseudofunctor.IsBiequivalence
