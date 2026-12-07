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

/-!
# Naturality of the chosen inverse unit

The complete six-stage image comparison is natural in arbitrary two-cells,
and local full faithfulness reflects that equality to the source comparison.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Whiskering a comparison-natural square on the right commutes with the
actual source and target pseudofunctor compositors. -/
private theorem unitImageHead
    (F : B ⥤ᵖ C) {x y z : B} {p₁ p₂ : x ⟶ y}
    (γ : p₁ ⟶ p₂) (s : y ⟶ z)
    {W₁ W₂ : F.obj x ⟶ F.obj y}
    (κ₁ : F.map p₁ ≅ W₁) (κ₂ : F.map p₂ ≅ W₂)
    (Wγ : W₁ ⟶ W₂)
    (hκ : F.map₂ γ ≫ κ₂.hom = κ₁.hom ≫ Wγ) :
    F.map₂ (γ ▷ s) ≫
        (F.mapComp p₂ s).hom ≫ (κ₂.hom ▷ F.map s) =
      (F.mapComp p₁ s).hom ≫
        (κ₁.hom ▷ F.map s) ≫ (Wγ ▷ F.map s) := by
  have hκRight :
      (F.map₂ γ ▷ F.map s) ≫ (κ₂.hom ▷ F.map s) =
        (κ₁.hom ▷ F.map s) ≫ (Wγ ▷ F.map s) := by
    simpa only [Bicategory.comp_whiskerRight] using
      congrArg (fun ξ => ξ ▷ F.map s) hκ
  rw [F.map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun ξ => (F.mapComp p₁ s).hom ≫ ξ) hκRight

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- Arbitrary-two-cell naturality of the six-stage unit comparison after
applying F. No source StrongTrans naturality field is assumed. -/
theorem unitNaturalityImageIso_naturality
    (hF : F.IsBiequivalence) {b b' : B} {f g : b ⟶ b'} (η : f ⟶ g) :
    let G := inversePseudofunctor hF
    let s := (unitPointEquivalence hF b).hom
    let s' := (unitPointEquivalence hF b').hom
    F.map₂ (G.map₂ (F.map₂ η) ▷ s') ≫
        (unitNaturalityImageIso hF g).hom =
      (unitNaturalityImageIso hF f).hom ≫ F.map₂ (s ◁ η) := by
  let G := inversePseudofunctor hF
  let eb := objObjPreimageEquivalence hF (F.obj b)
  let eb' := objObjPreimageEquivalence hF (F.obj b')
  let pf := G.map (F.map f)
  let pg := G.map (F.map g)
  let s := (unitPointEquivalence hF b).hom
  let s' := (unitPointEquivalence hF b').hom
  let Wf := (homTransport hF (F.obj b) (F.obj b')).obj (F.map f)
  let Wg := (homTransport hF (F.obj b) (F.obj b')).obj (F.map g)
  let ηF := F.map₂ η
  let gamma := G.map₂ ηF
  let Wη := (homTransport hF (F.obj b) (F.obj b')).map ηF
  let κf := inversePrelaxMapIso hF (F.map f)
  let κg := inversePrelaxMapIso hF (F.map g)
  let ef := unitPointHomImageIso hF b
  let ef' := unitPointHomImageIso hF b'
  let Af := (F.mapComp pf s').hom
  let Ag := (F.mapComp pg s').hom
  let Bf := κf.hom ▷ F.map s'
  let Bg := κg.hom ▷ F.map s'
  let Cf := Wf ◁ ef'.hom
  let Cg := Wg ◁ ef'.hom
  let Df := (Bicategory.SpecifiedEquivalence.transportCounitIso
    eb.toSpecified eb'.toSpecified (F.map f)).hom
  let Dg := (Bicategory.SpecifiedEquivalence.transportCounitIso
    eb.toSpecified eb'.toSpecified (F.map g)).hom
  let Ef := ef.inv ▷ F.map f
  let Eg := ef.inv ▷ F.map g
  let Ff := (F.mapComp s f).inv
  let Fg := (F.mapComp s g).inv
  let v0 := F.map₂ (gamma ▷ s')
  let v2 := Wη ▷ F.map s'
  let v3 := Wη ▷ eb'.hom
  let v4 := eb.hom ◁ ηF
  let v5 := F.map s ◁ ηF
  let v6 := F.map₂ (s ◁ η)
  let targetHom : Type v₂ := F.obj (G.obj (F.obj b)) ⟶ F.obj b'
  let targetCategory : Category.{w₂} targetHom := inferInstance
  have hκ : F.map₂ gamma ≫ κg.hom = κf.hom ≫ Wη := by
    exact inversePrelaxMapIso_naturality hF ηF
  have hHead : v0 ≫ Ag ≫ Bg = Af ≫ Bf ≫ v2 := by
    exact unitImageHead F gamma s' κf κg Wη hκ
  have hC : v2 ≫ Cg = Cf ≫ v3 := by
    exact (Bicategory.whisker_exchange Wη ef'.hom).symm
  have hD : v3 ≫ Dg = Df ≫ v4 := by
    exact Bicategory.SpecifiedEquivalence.transportCounitIso_naturality
      eb.toSpecified eb'.toSpecified ηF
  have hE : v4 ≫ Eg = Ef ≫ v5 := by
    exact Bicategory.whisker_exchange ef.inv ηF
  have hMap := F.map₂_whisker_left s η
  change v6 = (F.mapComp s f).hom ≫ v5 ≫ Fg at hMap
  have hFinal : v5 ≫ Fg = Ff ≫ v6 :=
    (Iso.eq_inv_comp (F.mapComp s f)).mpr hMap.symm
  let blockf := Af ≫ Bf
  let blockg := Ag ≫ Bg
  let suffixf := Cf ≫ (Df ≫ (Ef ≫ Ff))
  let suffixg := Cg ≫ (Dg ≫ (Eg ≫ Fg))
  have hJf : (unitNaturalityImageIso hF f).hom = blockf ≫ suffixf := by
    have h := unitNaturalityImageIso_hom hF f
    change (unitNaturalityImageIso hF f).hom =
      Af ≫ (Bf ≫ (Cf ≫ (Df ≫ (Ef ≫ Ff)))) at h
    exact h.trans
      (@Category.assoc targetHom targetCategory _ _ _ _ Af Bf suffixf).symm
  have hJg : (unitNaturalityImageIso hF g).hom = blockg ≫ suffixg := by
    have h := unitNaturalityImageIso_hom hF g
    change (unitNaturalityImageIso hF g).hom =
      Ag ≫ (Bg ≫ (Cg ≫ (Dg ≫ (Eg ≫ Fg)))) at h
    exact h.trans
      (@Category.assoc targetHom targetCategory _ _ _ _ Ag Bg suffixg).symm
  have hHeadBlock : v0 ≫ blockg = blockf ≫ v2 := by
    change v0 ≫ (Ag ≫ Bg) = (Af ≫ Bf) ≫ v2
    exact hHead.trans
      (@Category.assoc targetHom targetCategory _ _ _ _ Af Bf v2).symm
  have hPaste :
      v0 ≫ (blockg ≫ (Cg ≫ (Dg ≫ (Eg ≫ Fg)))) =
        blockf ≫ (Cf ≫ (Df ≫ (Ef ≫ (Ff ≫ v6)))) := by
    let e0 := (@Category.assoc targetHom targetCategory _ _ _ _
      v0 blockg (Cg ≫ (Dg ≫ (Eg ≫ Fg)))).symm
    let e1 := congrArg
      (fun z => z ≫ (Cg ≫ (Dg ≫ (Eg ≫ Fg)))) hHeadBlock
    let e2 := @Category.assoc targetHom targetCategory _ _ _ _
      blockf v2 (Cg ≫ (Dg ≫ (Eg ≫ Fg)))
    let e3 := congrArg (fun z => blockf ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _
        v2 Cg (Dg ≫ (Eg ≫ Fg))).symm
    let e4 := congrArg
      (fun z => blockf ≫ (z ≫ (Dg ≫ (Eg ≫ Fg)))) hC
    let e5 := congrArg (fun z => blockf ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _
        Cf v3 (Dg ≫ (Eg ≫ Fg)))
    let e6 := congrArg (fun z => blockf ≫ (Cf ≫ z))
      (@Category.assoc targetHom targetCategory _ _ _ _
        v3 Dg (Eg ≫ Fg)).symm
    let e7 := congrArg
      (fun z => blockf ≫ (Cf ≫ (z ≫ (Eg ≫ Fg)))) hD
    let e8 := congrArg (fun z => blockf ≫ (Cf ≫ z))
      (@Category.assoc targetHom targetCategory _ _ _ _
        Df v4 (Eg ≫ Fg))
    let e9 := congrArg (fun z => blockf ≫ (Cf ≫ (Df ≫ z)))
      (@Category.assoc targetHom targetCategory _ _ _ _ v4 Eg Fg).symm
    let e10 := congrArg
      (fun z => blockf ≫ (Cf ≫ (Df ≫ (z ≫ Fg)))) hE
    let e11 := congrArg (fun z => blockf ≫ (Cf ≫ (Df ≫ z)))
      (@Category.assoc targetHom targetCategory _ _ _ _ Ef v5 Fg)
    let e12 := congrArg
      (fun z => blockf ≫ (Cf ≫ (Df ≫ (Ef ≫ z)))) hFinal
    exact e0.trans (e1.trans (e2.trans (e3.trans (e4.trans
      (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans
        (e10.trans (e11.trans e12)))))))))))
  have hWordLeft :
      v0 ≫ (unitNaturalityImageIso hF g).hom =
        v0 ≫ (blockg ≫ suffixg) :=
    congrArg (fun z => v0 ≫ z) hJg
  have hWordRightRaw :
      (unitNaturalityImageIso hF f).hom ≫ v6 =
        (blockf ≫ suffixf) ≫ v6 :=
    congrArg (fun z => z ≫ v6) hJf
  have hWordRightAssoc :
      (blockf ≫ suffixf) ≫ v6 =
        blockf ≫ (Cf ≫ (Df ≫ (Ef ≫ (Ff ≫ v6)))) := by
    let e0 := @Category.assoc targetHom targetCategory _ _ _ _
      blockf suffixf v6
    let e1 := congrArg (fun z => blockf ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _
        Cf (Df ≫ (Ef ≫ Ff)) v6)
    let e2 := congrArg (fun z => blockf ≫ (Cf ≫ z))
      (@Category.assoc targetHom targetCategory _ _ _ _
        Df (Ef ≫ Ff) v6)
    let e3 := congrArg (fun z => blockf ≫ (Cf ≫ (Df ≫ z)))
      (@Category.assoc targetHom targetCategory _ _ _ _ Ef Ff v6)
    exact e0.trans (e1.trans (e2.trans e3))
  exact hWordLeft.trans
    (hPaste.trans (hWordRightRaw.trans hWordRightAssoc).symm)

/-- Naturality of the reflected chosen-unit comparison. This is the literal
`StrongTrans.naturality_naturality` field for `F.comp G ⟶ id B`, obtained by
reflecting the checked six-stage image equality through the locally fully
faithful Hom functor. -/
theorem unitNaturalityIso_naturality
    (hF : F.IsBiequivalence) {b b' : B} {f g : b ⟶ b'} (eta : f ⟶ g) :
    let G := inversePseudofunctor hF
    let P := F.comp G
    let I := Pseudofunctor.id B
    let s := (unitPointEquivalence hF b).hom
    let s' := (unitPointEquivalence hF b').hom
    P.map₂ eta ▷ s' ≫ (unitNaturalityIso hF g).hom =
      (unitNaturalityIso hF f).hom ≫ s ◁ I.map₂ eta := by
  let G := inversePseudofunctor hF
  let sourceObj := G.obj (F.obj b)
  let s := (unitPointEquivalence hF b).hom
  let s' := (unitPointEquivalence hF b').hom
  let Nf := unitNaturalityIso hF f
  let Ng := unitNaturalityIso hF g
  let Jf := unitNaturalityImageIso hF f
  let Jg := unitNaturalityImageIso hF g
  let gamma := G.map₂ (F.map₂ eta)
  let H := F.toPrelaxFunctor.mapFunctor sourceObj b'
  let _ : H.IsEquivalence := hF.mapFunctor_isEquivalence sourceObj b'
  let FF := Functor.FullyFaithful.ofFullyFaithful H
  change gamma ▷ s' ≫ Ng.hom = Nf.hom ≫ s ◁ eta
  have hLeftComp :=
    F.toPrelaxFunctor.map₂_comp (gamma ▷ s') Ng.hom
  have hRightComp :=
    F.toPrelaxFunctor.map₂_comp Nf.hom (s ◁ eta)
  have hNg : F.map₂ Ng.hom = Jg.hom :=
    unitNaturalityIso_hom_map hF g
  have hNf : F.map₂ Nf.hom = Jf.hom :=
    unitNaturalityIso_hom_map hF f
  have hImage := unitNaturalityImageIso_naturality hF eta
  change F.map₂ (gamma ▷ s') ≫ Jg.hom =
    Jf.hom ≫ F.map₂ (s ◁ eta) at hImage
  have hNgContext :
      F.map₂ (gamma ▷ s') ≫ F.map₂ Ng.hom =
        F.map₂ (gamma ▷ s') ≫ Jg.hom :=
    congrArg (fun z => F.map₂ (gamma ▷ s') ≫ z) hNg
  have hNfContext :
      Jf.hom ≫ F.map₂ (s ◁ eta) =
        F.map₂ Nf.hom ≫ F.map₂ (s ◁ eta) :=
    congrArg (fun z => z ≫ F.map₂ (s ◁ eta)) hNf.symm
  have hMapped :
      F.map₂ ((gamma ▷ s') ≫ Ng.hom) =
        F.map₂ (Nf.hom ≫ (s ◁ eta)) :=
    hLeftComp.trans
      (hNgContext.trans
        (hImage.trans (hNfContext.trans hRightComp.symm)))
  apply FF.map_injective
  change F.map₂ ((gamma ▷ s') ≫ Ng.hom) =
    F.map₂ (Nf.hom ≫ (s ◁ eta))
  exact hMapped

end CategoryTheory.Pseudofunctor.IsBiequivalence
