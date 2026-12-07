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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Counit.Identity
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Composition compatibility of the chosen inverse counit

The composite source compositor is the actual mapped chosen inverse compositor followed by
F.mapComp. The counit composition equation retains its six-factor native word and reduces
its Ω/J paste through the generic specified-equivalence theorem.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- Prospective compositor of the source composite `inversePrelax.comp F`.

It is the actual image of the lifted inverse compositor, followed by the
original compositor of `F`; no pseudofunctor structure on the inverse carrier
is assumed. -/
noncomputable def inverseCounitSourceMapCompIso (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    F.map ((inversePrelax hF).map (f ≫ g)) ≅
      F.map ((inversePrelax hF).map f) ≫
        F.map ((inversePrelax hF).map g) :=
  F.map₂Iso (inversePrelaxMapCompIso hF f g) ≪≫
    F.mapComp ((inversePrelax hF).map f) ((inversePrelax hF).map g)

@[simp]
theorem inverseCounitSourceMapCompIso_hom (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    (inverseCounitSourceMapCompIso hF f g).hom =
      F.map₂ (inversePrelaxMapCompIso hF f g).hom ≫
        (F.mapComp ((inversePrelax hF).map f)
          ((inversePrelax hF).map g)).hom :=
  rfl

@[simp]
theorem inverseCounitSourceMapCompIso_inv (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    (inverseCounitSourceMapCompIso hF f g).inv =
      (F.mapComp ((inversePrelax hF).map f)
          ((inversePrelax hF).map g)).inv ≫
        F.map₂ (inversePrelaxMapCompIso hF f g).inv :=
  rfl

/-- Expanding the lifted compositor image cancels the original
`F.mapComp⁻¹ ; F.mapComp` pair and retains the actual κ/Ω comparison word. -/
theorem inverseCounitSourceMapCompIso_hom_expanded
    (hF : F.IsBiequivalence) {c d k : C}
    (f : c ⟶ d) (g : d ⟶ k) :
    let G := inversePrelax hF
    let Wg := (homTransport hF d k).obj g
    let κfg := inversePrelaxMapIso hF (f ≫ g)
    let κf := inversePrelaxMapIso hF f
    let κg := inversePrelaxMapIso hF g
    let Ωfg := homTransportMapCompIso hF f g
    (inverseCounitSourceMapCompIso hF f g).hom =
      κfg.hom ≫ Ωfg.hom ≫ (κf.inv ▷ Wg) ≫
        (F.map (G.map f) ◁ κg.inv) := by
  let G := inversePrelax hF
  let Wg := (homTransport hF d k).obj g
  let κfg := inversePrelaxMapIso hF (f ≫ g)
  let κf := inversePrelaxMapIso hF f
  let κg := inversePrelaxMapIso hF g
  let Ωfg := homTransportMapCompIso hF f g
  let Mfg := inversePrelaxMapCompImageIso hF f g
  let targetHom : Type v₂ :=
    F.obj (objPreimage hF c) ⟶ F.obj (objPreimage hF k)
  let targetCategory : Category.{w₂} targetHom := inferInstance
  let source : targetHom := F.map (G.map (f ≫ g))
  let mappedComposite : targetHom := F.map (G.map f ≫ G.map g)
  let target : targetHom := F.map (G.map f) ≫ F.map (G.map g)
  let Pfg : mappedComposite ≅ target := F.mapComp (G.map f) (G.map g)
  let word : source ⟶ target :=
    κfg.hom ≫ Ωfg.hom ≫ (κf.inv ▷ Wg) ≫
      (F.map (G.map f) ◁ κg.inv)
  have hμ := inversePrelaxMapCompIso_hom_map hF f g
  change F.map₂ (inversePrelaxMapCompIso hF f g).hom = Mfg.hom at hμ
  have hImage := inversePrelaxMapCompImageIso_hom hF f g
  change Mfg.hom =
    κfg.hom ≫ (Ωfg.hom ≫ ((κf.inv ▷ Wg) ≫
      ((F.map (G.map f) ◁ κg.inv) ≫ Pfg.inv))) at hImage
  have hAppend :
      word ≫ Pfg.inv =
        κfg.hom ≫ (Ωfg.hom ≫ ((κf.inv ▷ Wg) ≫
          ((F.map (G.map f) ◁ κg.inv) ≫ Pfg.inv))) := by
    have h₀ := @Category.assoc targetHom targetCategory _ _ _ _
      κfg.hom (Ωfg.hom ≫ (κf.inv ▷ Wg) ≫
        (F.map (G.map f) ◁ κg.inv)) Pfg.inv
    have h₁ := congrArg
      (fun z : (homTransport hF c k).obj (f ≫ g) ⟶ mappedComposite =>
        κfg.hom ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _
        Ωfg.hom ((κf.inv ▷ Wg) ≫
          (F.map (G.map f) ◁ κg.inv)) Pfg.inv)
    have h₂ := congrArg
      (fun z : ((homTransport hF c d).obj f ≫ Wg) ⟶ mappedComposite =>
        κfg.hom ≫ (Ωfg.hom ≫ z))
      (@Category.assoc targetHom targetCategory _ _ _ _
        (κf.inv ▷ Wg) (F.map (G.map f) ◁ κg.inv) Pfg.inv)
    exact h₀.trans (h₁.trans h₂)
  have hImageGrouped : Mfg.hom = word ≫ Pfg.inv :=
    hImage.trans hAppend.symm
  have hLift :
      F.map₂ (inversePrelaxMapCompIso hF f g).hom = word ≫ Pfg.inv :=
    hμ.trans hImageGrouped
  have hComposite := inverseCounitSourceMapCompIso_hom hF f g
  change (inverseCounitSourceMapCompIso hF f g).hom =
    F.map₂ (inversePrelaxMapCompIso hF f g).hom ≫ Pfg.hom at hComposite
  have hSubstitute :
      F.map₂ (inversePrelaxMapCompIso hF f g).hom ≫ Pfg.hom =
        (word ≫ Pfg.inv) ≫ Pfg.hom :=
    congrArg (fun z : source ⟶ mappedComposite => z ≫ Pfg.hom) hLift
  have hReassociate :
      (word ≫ Pfg.inv) ≫ Pfg.hom = word ≫ (Pfg.inv ≫ Pfg.hom) :=
    @Category.assoc targetHom targetCategory _ _ _ _ word Pfg.inv Pfg.hom
  have hCancel :
      word ≫ (Pfg.inv ≫ Pfg.hom) = word ≫ 𝟙 target :=
    congrArg (fun z : target ⟶ target => word ≫ z) Pfg.inv_hom_id
  have hFinish : word ≫ 𝟙 target = word := targetCategory.comp_id word
  exact hComposite.trans
    (hSubstitute.trans (hReassociate.trans (hCancel.trans hFinish)))

/-- The exact six-factor word for counit composition compatibility.
The following theorem identifies it with the chosen naturality comparison
at `f ≫ g`, retaining the actual source compositor. -/
noncomputable def inverseCounitNaturalityCompWord
    (hF : F.IsBiequivalence) {c d k : C}
    (f : c ⟶ d) (g : d ⟶ k) :
    F.map ((inversePrelax hF).map (f ≫ g)) ≫
        (objObjPreimageEquivalence hF k).hom ⟶
      (objObjPreimageEquivalence hF c).hom ≫ (f ≫ g) :=
  let G := inversePrelax hF
  let ec := objObjPreimageEquivalence hF c
  let ed := objObjPreimageEquivalence hF d
  let ek := objObjPreimageEquivalence hF k
  ((inverseCounitSourceMapCompIso hF f g).hom ▷ ek.hom) ≫
    (α_ (F.map (G.map f)) (F.map (G.map g)) ek.hom).hom ≫
    F.map (G.map f) ◁ (inverseCounitNaturalityIso hF g).hom ≫
    (α_ (F.map (G.map f)) ed.hom g).inv ≫
    ((inverseCounitNaturalityIso hF f).hom ▷ g) ≫
    (α_ ec.hom f g).hom

/-- Normalized composition equation for the prospective chosen counit.  The
right-hand side is the exact six-factor native StrongTrans word. -/
theorem inverseCounitNaturalityIso_comp
    (hF : F.IsBiequivalence) {c d k : C}
    (f : c ⟶ d) (g : d ⟶ k) :
    (inverseCounitNaturalityIso hF (f ≫ g)).hom =
      inverseCounitNaturalityCompWord hF f g := by
  let G := inversePrelax hF
  let ec := objObjPreimageEquivalence hF c
  let ed := objObjPreimageEquivalence hF d
  let ek := objObjPreimageEquivalence hF k
  let A := F.map (G.map f)
  let D := F.map (G.map g)
  let Wf := (homTransport hF c d).obj f
  let Wg := (homTransport hF d k).obj g
  let Wfg := (homTransport hF c k).obj (f ≫ g)
  let κf := inversePrelaxMapIso hF f
  let κg := inversePrelaxMapIso hF g
  let κfg := inversePrelaxMapIso hF (f ≫ g)
  let Ω := homTransportMapCompIso hF f g
  let TΩ := Bicategory.SpecifiedEquivalence.transportMapCompIso
    ec.toSpecified ed.toSpecified ek.toSpecified f g
  let Nf := inverseCounitNaturalityIso hF f
  let Ng := inverseCounitNaturalityIso hF g
  let Nfg := inverseCounitNaturalityIso hF (f ≫ g)
  let Jf := Bicategory.SpecifiedEquivalence.transportCounitIso
    ec.toSpecified ed.toSpecified f
  let Jg := Bicategory.SpecifiedEquivalence.transportCounitIso
    ed.toSpecified ek.toSpecified g
  let Jfg := Bicategory.SpecifiedEquivalence.transportCounitIso
    ec.toSpecified ek.toSpecified (f ≫ g)
  let Cμ := inverseCounitSourceMapCompIso hF f g
  let targetHom : Type v₂ := F.obj (objPreimage hF c) ⟶ k
  let targetCategory : Category.{w₂} targetHom := inferInstance
  let source : F.obj (objPreimage hF c) ⟶ k :=
    F.map (G.map (f ≫ g)) ≫ ek.hom
  let middle : F.obj (objPreimage hF c) ⟶ k :=
    (A ≫ D) ≫ ek.hom
  let target : F.obj (objPreimage hF c) ⟶ k :=
    ec.hom ≫ (f ≫ g)
  have hNf : Nf.hom = (κf.hom ▷ ed.hom) ≫ Jf.hom := rfl
  have hNg : Ng.hom = (κg.hom ▷ ek.hom) ≫ Jg.hom := rfl
  have hNfg : Nfg.hom = (κfg.hom ▷ ek.hom) ≫ Jfg.hom := rfl
  have hΩ : Ω.hom = TΩ.hom := rfl
  let c₀ := κfg.hom
  let c₁ := Ω.hom
  let c₂ := κf.inv ▷ Wg
  let c₃ := A ◁ κg.inv
  let s₀ : source ⟶ Wfg ≫ ek.hom := c₀ ▷ ek.hom
  let s₁ : (Wfg ≫ ek.hom) ⟶ (Wf ≫ Wg) ≫ ek.hom :=
    c₁ ▷ ek.hom
  let s₂ : ((Wf ≫ Wg) ≫ ek.hom) ⟶ (A ≫ Wg) ≫ ek.hom :=
    c₂ ▷ ek.hom
  let s₃ : ((A ≫ Wg) ≫ ek.hom) ⟶ middle := c₃ ▷ ek.hom
  have hC : Cμ.hom = c₀ ≫ c₁ ≫ c₂ ≫ c₃ := by
    dsimp only [Cμ, c₀, c₁, c₂, c₃, κfg, Ω, κf, Wg, A, κg, G]
    exact inverseCounitSourceMapCompIso_hom_expanded hF f g
  have hCWhisker :
      Cμ.hom ▷ ek.hom = (c₀ ≫ c₁ ≫ c₂ ≫ c₃) ▷ ek.hom :=
    congrArg (fun z => z ▷ ek.hom) hC
  have hCDistribute :
      (c₀ ≫ c₁ ≫ c₂ ≫ c₃) ▷ ek.hom =
        s₀ ≫ s₁ ≫ s₂ ≫ s₃ := by
    have h₀ :
        (c₀ ≫ c₁ ≫ c₂ ≫ c₃) ▷ ek.hom =
          s₀ ≫ ((c₁ ≫ c₂ ≫ c₃) ▷ ek.hom) :=
      Bicategory.comp_whiskerRight c₀ (c₁ ≫ c₂ ≫ c₃) ek.hom
    have h₁ :
        (c₁ ≫ c₂ ≫ c₃) ▷ ek.hom = s₁ ≫ ((c₂ ≫ c₃) ▷ ek.hom) :=
      Bicategory.comp_whiskerRight c₁ (c₂ ≫ c₃) ek.hom
    have h₂ : (c₂ ≫ c₃) ▷ ek.hom = s₂ ≫ s₃ :=
      Bicategory.comp_whiskerRight c₂ c₃ ek.hom
    have hTail :
        (c₁ ≫ c₂ ≫ c₃) ▷ ek.hom = s₁ ≫ (s₂ ≫ s₃) :=
      h₁.trans (congrArg (fun z => s₁ ≫ z) h₂)
    exact h₀.trans (congrArg (fun z => s₀ ≫ z) hTail)
  let nfCore := (κf.hom ▷ ed.hom) ≫ Jf.hom
  let ngCore := (κg.hom ▷ ek.hom) ≫ Jg.hom
  have hVcomp :
      Bicategory.leftAdjointSquare.vcomp Nf.hom Ng.hom =
        Bicategory.leftAdjointSquare.vcomp nfCore ngCore := by
    have hLeft := congrArg
      (fun z : (A ≫ ed.hom) ⟶ (ec.hom ≫ f) =>
        Bicategory.leftAdjointSquare.vcomp z Ng.hom) hNf
    have hRight := congrArg
      (fun z : (D ≫ ek.hom) ⟶ (ed.hom ≫ g) =>
        Bicategory.leftAdjointSquare.vcomp nfCore z) hNg
    exact hLeft.trans hRight
  let v₀ := (α_ A D ek.hom).hom
  let gHom := A ◁ (κg.hom ▷ ek.hom)
  let gJ := A ◁ Jg.hom
  let v₁ := (α_ A ed.hom g).inv
  let fHom := (κf.hom ▷ ed.hom) ▷ g
  let fJ := Jf.hom ▷ g
  let v₂ := (α_ ec.hom f g).hom
  have hGDistribute : A ◁ ngCore = gHom ≫ gJ := by
    dsimp only [ngCore, gHom, gJ]
    exact Bicategory.whiskerLeft_comp A (κg.hom ▷ ek.hom) Jg.hom
  have hFDistribute : nfCore ▷ g = fHom ≫ fJ := by
    dsimp only [nfCore, fHom, fJ]
    exact Bicategory.comp_whiskerRight (κf.hom ▷ ed.hom) Jf.hom g
  have hVRaw :
      Bicategory.leftAdjointSquare.vcomp nfCore ngCore =
        v₀ ≫ (A ◁ ngCore) ≫ v₁ ≫ (nfCore ▷ g) ≫ v₂ := rfl
  have hVExpose :
      Bicategory.leftAdjointSquare.vcomp nfCore ngCore =
        v₀ ≫ (gHom ≫ gJ) ≫ v₁ ≫ (fHom ≫ fJ) ≫ v₂ := by
    have hLeft := congrArg
      (fun z : (A ≫ (D ≫ ek.hom)) ⟶ (A ≫ (ed.hom ≫ g)) =>
        v₀ ≫ z ≫ v₁ ≫ (nfCore ▷ g) ≫ v₂)
      hGDistribute
    have hRight := congrArg
      (fun z : ((A ≫ ed.hom) ≫ g) ⟶ ((ec.hom ≫ f) ≫ g) =>
        v₀ ≫ (gHom ≫ gJ) ≫ v₁ ≫ z ≫ v₂)
      hFDistribute
    exact hVRaw.trans (hLeft.trans hRight)
  have hCompWord :
      inverseCounitNaturalityCompWord hF f g =
        (Cμ.hom ▷ ek.hom) ≫
          Bicategory.leftAdjointSquare.vcomp Nf.hom Ng.hom := rfl
  have hExpose :
      inverseCounitNaturalityCompWord hF f g =
        (s₀ ≫ s₁ ≫ s₂ ≫ s₃) ≫
          (v₀ ≫ (gHom ≫ gJ) ≫ v₁ ≫ (fHom ≫ fJ) ≫ v₂) := by
    have e₀ := hCompWord
    have e₁ := congrArg
      (fun z : source ⟶ middle =>
        z ≫ Bicategory.leftAdjointSquare.vcomp Nf.hom Ng.hom)
      hCWhisker
    have e₂ := congrArg
      (fun z : source ⟶ middle =>
        z ≫ Bicategory.leftAdjointSquare.vcomp Nf.hom Ng.hom)
      hCDistribute
    have e₃ := congrArg
      (fun z : middle ⟶ target => (s₀ ≫ s₁ ≫ s₂ ≫ s₃) ≫ z)
      hVcomp
    have e₄ := congrArg
      (fun z : middle ⟶ target => (s₀ ≫ s₁ ≫ s₂ ≫ s₃) ≫ z)
      hVExpose
    exact e₀.trans (e₁.trans (e₂.trans (e₃.trans e₄)))
  let Kg := Bicategory.whiskerLeftIso A
    (Bicategory.whiskerRightIso κg ek.hom)
  let v₀g := (α_ A Wg ek.hom).hom
  have hNatG : s₃ ≫ v₀ = v₀g ≫ Kg.inv := by
    dsimp only [s₃, c₃, v₀, v₀g, Kg]
    exact Bicategory.associator_naturality_middle A κg.inv ek.hom
  have hCancelG : s₃ ≫ (v₀ ≫ gHom) = v₀g := by
    have hGroup : s₃ ≫ (v₀ ≫ gHom) = (s₃ ≫ v₀) ≫ gHom :=
      (@Category.assoc targetHom targetCategory _ _ _ _ s₃ v₀ gHom).symm
    have hSubstitute :
        (s₃ ≫ v₀) ≫ gHom = (v₀g ≫ Kg.inv) ≫ Kg.hom :=
      congrArg
        (fun z : ((A ≫ Wg) ≫ ek.hom) ⟶ (A ≫ (D ≫ ek.hom)) => z ≫ gHom)
        hNatG
    have hAssociate :
        (v₀g ≫ Kg.inv) ≫ Kg.hom = v₀g ≫ (Kg.inv ≫ Kg.hom) :=
      @Category.assoc targetHom targetCategory _ _ _ _ v₀g Kg.inv Kg.hom
    have hCancel :
        v₀g ≫ (Kg.inv ≫ Kg.hom) = v₀g ≫ 𝟙 (A ≫ (Wg ≫ ek.hom)) :=
      congrArg
        (fun z : (A ≫ (Wg ≫ ek.hom)) ⟶ (A ≫ (Wg ≫ ek.hom)) => v₀g ≫ z)
        Kg.inv_hom_id
    have hFinish : v₀g ≫ 𝟙 (A ≫ (Wg ≫ ek.hom)) = v₀g :=
      targetCategory.comp_id v₀g
    exact hGroup.trans (hSubstitute.trans (hAssociate.trans (hCancel.trans hFinish)))
  let v₀f := (α_ Wf Wg ek.hom).hom
  let xF := κf.inv ▷ (Wg ≫ ek.hom)
  have hMoveF : s₂ ≫ v₀g = v₀f ≫ xF := by
    dsimp only [s₂, c₂, v₀g, v₀f, xF]
    exact Bicategory.associator_naturality_left κf.inv Wg ek.hom
  let wJ := Wf ◁ Jg.hom
  let xF₂ := κf.inv ▷ (ed.hom ≫ g)
  have hExchangeF : xF ≫ gJ = wJ ≫ xF₂ := by
    dsimp only [xF, gJ, wJ, xF₂, A]
    exact (Bicategory.whisker_exchange κf.inv Jg.hom).symm
  let Kf := Bicategory.whiskerRightIso
    (Bicategory.whiskerRightIso κf ed.hom) g
  let v₁f := (α_ Wf ed.hom g).inv
  have hNatF : xF₂ ≫ v₁ = v₁f ≫ Kf.inv := by
    dsimp only [xF₂, v₁, v₁f, Kf, A]
    exact Bicategory.associator_inv_naturality_left κf.inv ed.hom g
  have hCancelF : xF₂ ≫ (v₁ ≫ fHom) = v₁f := by
    have hGroup : xF₂ ≫ (v₁ ≫ fHom) = (xF₂ ≫ v₁) ≫ fHom :=
      (@Category.assoc targetHom targetCategory _ _ _ _ xF₂ v₁ fHom).symm
    have hSubstitute :
        (xF₂ ≫ v₁) ≫ fHom = (v₁f ≫ Kf.inv) ≫ Kf.hom :=
      congrArg
        (fun z : (Wf ≫ (ed.hom ≫ g)) ⟶ ((A ≫ ed.hom) ≫ g) => z ≫ fHom)
        hNatF
    have hAssociate :
        (v₁f ≫ Kf.inv) ≫ Kf.hom = v₁f ≫ (Kf.inv ≫ Kf.hom) :=
      @Category.assoc targetHom targetCategory _ _ _ _ v₁f Kf.inv Kf.hom
    have hCancel :
        v₁f ≫ (Kf.inv ≫ Kf.hom) = v₁f ≫ 𝟙 ((Wf ≫ ed.hom) ≫ g) :=
      congrArg
        (fun z : ((Wf ≫ ed.hom) ≫ g) ⟶ ((Wf ≫ ed.hom) ≫ g) => v₁f ≫ z)
        Kf.inv_hom_id
    have hFinish : v₁f ≫ 𝟙 ((Wf ≫ ed.hom) ≫ g) = v₁f :=
      targetCategory.comp_id v₁f
    exact hGroup.trans (hSubstitute.trans (hAssociate.trans (hCancel.trans hFinish)))
  have hKappaLayer :
      (s₀ ≫ s₁ ≫ s₂ ≫ s₃) ≫
          (v₀ ≫ (gHom ≫ gJ) ≫ v₁ ≫ (fHom ≫ fJ) ≫ v₂) =
        s₀ ≫ s₁ ≫
          (v₀f ≫ wJ ≫ v₁f ≫ fJ ≫ v₂) := by
    bicat_rewrite using hCancelG
    bicat_rewrite using hMoveF
    bicat_rewrite using hExchangeF
    bicat_rewrite using hCancelF
    bicategory
  have hGeneric :=
    Bicategory.SpecifiedEquivalence.transportCounit_comp
      ec.toSpecified ed.toSpecified ek.toSpecified f g
  have hOmegaWhisker :
      Ω.hom ▷ ek.hom = TΩ.hom ▷ ek.hom :=
    congrArg (fun z => z ▷ ek.hom) hΩ
  have hGenericActual :
      (Ω.hom ▷ ek.hom) ≫
          Bicategory.leftAdjointSquare.vcomp Jf.hom Jg.hom =
        Jfg.hom :=
    (congrArg
      (fun z => z ≫
        Bicategory.leftAdjointSquare.vcomp Jf.hom Jg.hom)
      hOmegaWhisker).trans hGeneric
  have hVJ :
      Bicategory.leftAdjointSquare.vcomp Jf.hom Jg.hom =
        v₀f ≫ wJ ≫ v₁f ≫ fJ ≫ v₂ := rfl
  have hTransportWord :
      s₁ ≫ (v₀f ≫ wJ ≫ v₁f ≫ fJ ≫ v₂) = Jfg.hom := by
    have hWordToVcomp := congrArg (fun z => s₁ ≫ z) hVJ.symm
    have hActual :
        s₁ ≫ Bicategory.leftAdjointSquare.vcomp Jf.hom Jg.hom =
          Jfg.hom := by
      dsimp only [s₁, c₁]
      exact hGenericActual
    exact hWordToVcomp.trans hActual
  have hReduced :
      inverseCounitNaturalityCompWord hF f g =
        s₀ ≫ Jfg.hom :=
    hExpose.trans
      (hKappaLayer.trans
        (congrArg (fun z => s₀ ≫ z) hTransportWord))
  exact hNfg.trans hReduced.symm

/-- The same equation in the exact native StrongTrans field shape.  The
identity pseudofunctor compositor is reflexive; no arbitrary target cap is
discarded. -/
theorem inverseCounitNaturalityIso_comp_field
    (hF : F.IsBiequivalence) {c d k : C}
    (f : c ⟶ d) (g : d ⟶ k) :
    (inverseCounitNaturalityIso hF (f ≫ g)).hom ≫
        (objObjPreimageEquivalence hF c).hom ◁
          ((Pseudofunctor.id C).mapComp f g).hom =
      inverseCounitNaturalityCompWord hF f g := by
  let targetHom : Type v₂ := F.obj (objPreimage hF c) ⟶ k
  let targetCategory : Category.{w₂} targetHom := inferInstance
  have hRightIdentity :
      (inverseCounitNaturalityIso hF (f ≫ g)).hom ≫
          𝟙 ((objObjPreimageEquivalence hF c).hom ≫ (f ≫ g)) =
        (inverseCounitNaturalityIso hF (f ≫ g)).hom :=
    @Category.comp_id targetHom targetCategory _ _
      (inverseCounitNaturalityIso hF (f ≫ g)).hom
  change
    (inverseCounitNaturalityIso hF (f ≫ g)).hom ≫
        (objObjPreimageEquivalence hF c).hom ◁ 𝟙 (f ≫ g) = _
  rw [Bicategory.whiskerLeft_id]
  exact hRightIdentity.trans (inverseCounitNaturalityIso_comp hF f g)

end CategoryTheory.Pseudofunctor.IsBiequivalence
