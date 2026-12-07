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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Pseudofunctor
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Transport

/-!
# Naturality of the chosen inverse counit

The actual chosen object equivalences give a five-stage counit naturality isomorphism. Its
square is natural in arbitrary original two-cells and uses the generic specified-equivalence
transport square without changing the chosen κ or counit data.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- Naturality isomorphism of the prospective counit at a one-cell.

All five stages are retained: the local-counit comparison `κ_f`, two genuine
associators, the chosen object-equivalence counit, and the right unitor. -/
noncomputable def inverseCounitNaturalityIso (hF : F.IsBiequivalence)
    {c d : C} (f : c ⟶ d) :
    F.map ((inversePrelax hF).map f) ≫
        (objObjPreimageEquivalence hF d).hom ≅
      (objObjPreimageEquivalence hF c).hom ≫ f := by
  let ec := objObjPreimageEquivalence hF c
  let ed := objObjPreimageEquivalence hF d
  exact
    whiskerRightIso (inversePrelaxMapIso hF f) ed.hom ≪≫
    Bicategory.SpecifiedEquivalence.transportCounitIso
      ec.toSpecified ed.toSpecified f

/-- Hom word of the complete chosen counit naturality isomorphism. -/
@[simp]
theorem inverseCounitNaturalityIso_hom (hF : F.IsBiequivalence)
    {c d : C} (f : c ⟶ d) :
    let ec := objObjPreimageEquivalence hF c
    let ed := objObjPreimageEquivalence hF d
    let s₁ := whiskerRightIso (inversePrelaxMapIso hF f) ed.hom
    let s₂ := α_ ec.hom (f ≫ ed.inv) ed.hom
    let s₃ := whiskerLeftIso ec.hom (α_ f ed.inv ed.hom)
    let s₄ := whiskerLeftIso ec.hom (whiskerLeftIso f ed.counit)
    let s₅ := whiskerLeftIso ec.hom (ρ_ f)
    (inverseCounitNaturalityIso hF f).hom =
      s₁.hom ≫ s₂.hom ≫ s₃.hom ≫ s₄.hom ≫ s₅.hom :=
  rfl

/-- Inverse word of the complete chosen counit naturality isomorphism. -/
@[simp]
theorem inverseCounitNaturalityIso_inv (hF : F.IsBiequivalence)
    {c d : C} (f : c ⟶ d) :
    let ec := objObjPreimageEquivalence hF c
    let ed := objObjPreimageEquivalence hF d
    let s₁ := whiskerRightIso (inversePrelaxMapIso hF f) ed.hom
    let s₂ := α_ ec.hom (f ≫ ed.inv) ed.hom
    let s₃ := whiskerLeftIso ec.hom (α_ f ed.inv ed.hom)
    let s₄ := whiskerLeftIso ec.hom (whiskerLeftIso f ed.counit)
    let s₅ := whiskerLeftIso ec.hom (ρ_ f)
    (inverseCounitNaturalityIso hF f).inv =
      (((s₅.inv ≫ s₄.inv) ≫ s₃.inv) ≫ s₂.inv) ≫ s₁.inv :=
  rfl

/-- Naturality of the chosen counit comparison in an arbitrary original
2-cell.  This uses only naturality of the actual local-counit comparison and
the literal right-associated transport action. -/
theorem inverseCounitNaturalityIso_naturality (hF : F.IsBiequivalence)
    {c d : C} {f g : c ⟶ d} (η : f ⟶ g) :
    (F.map₂ ((inversePrelax hF).map₂ η) ▷
        (objObjPreimageEquivalence hF d).hom) ≫
      (inverseCounitNaturalityIso hF g).hom =
    (inverseCounitNaturalityIso hF f).hom ≫
      (objObjPreimageEquivalence hF c).hom ◁ η := by
  let ec := objObjPreimageEquivalence hF c
  let ed := objObjPreimageEquivalence hF d
  let E := F.obj (objPreimage hF c)
  let D := F.obj (objPreimage hF d)
  let G := inversePrelax hF
  let Af : E ⟶ D := F.map (G.map f)
  let Ag : E ⟶ D := F.map (G.map g)
  let Wf : E ⟶ D := (homTransport hF c d).obj f
  let Wg : E ⟶ D := (homTransport hF c d).obj g
  let κf := inversePrelaxMapIso hF f
  let κg := inversePrelaxMapIso hF g
  let targetHom : Type v₂ := E ⟶ d
  let targetCategory : Category.{w₂} targetHom := inferInstance
  let source : targetHom := Af ≫ ed.hom
  let afterMap : targetHom := Ag ≫ ed.hom
  let beforeJ : targetHom := Wf ≫ ed.hom
  let afterK : targetHom := Wg ≫ ed.hom
  let beforeTarget : targetHom := ec.hom ≫ f
  let target : targetHom := ec.hom ≫ g
  let Kf : source ⟶ beforeJ := κf.hom ▷ ed.hom
  let Kg : afterMap ⟶ afterK := κg.hom ▷ ed.hom
  let Jf : @Iso targetHom targetCategory beforeJ beforeTarget :=
    Bicategory.SpecifiedEquivalence.transportCounitIso
      ec.toSpecified ed.toSpecified f
  let Jg : @Iso targetHom targetCategory afterK target :=
    Bicategory.SpecifiedEquivalence.transportCounitIso
      ec.toSpecified ed.toSpecified g
  let v₀ : source ⟶ afterMap := F.map₂ (G.map₂ η) ▷ ed.hom
  let v₁ : beforeJ ⟶ afterK := (homTransport hF c d).map η ▷ ed.hom
  let v₂ : beforeTarget ⟶ target := ec.hom ◁ η
  let R : (E ⟶ D) ⥤ targetHom := Bicategory.postcomp E ed.hom
  have hκ := inversePrelaxMapIso_naturality hF η
  have hFirst : v₀ ≫ Kg = Kf ≫ v₁ := by
    have hLeft :
        v₀ ≫ Kg = R.map (F.map₂ (G.map₂ η) ≫ κg.hom) :=
      (R.map_comp (F.map₂ (G.map₂ η)) κg.hom).symm
    have hMiddle :
        R.map (F.map₂ (G.map₂ η) ≫ κg.hom) =
          R.map (κf.hom ≫ (homTransport hF c d).map η) :=
      congrArg R.map hκ
    have hRight :
        R.map (κf.hom ≫ (homTransport hF c d).map η) = Kf ≫ v₁ :=
      R.map_comp κf.hom ((homTransport hF c d).map η)
    exact hLeft.trans (hMiddle.trans hRight)
  have hSecond : v₁ ≫ Jg.hom = Jf.hom ≫ v₂ :=
    Bicategory.SpecifiedEquivalence.transportCounitIso_naturality
      ec.toSpecified ed.toSpecified η
  let Nf := inverseCounitNaturalityIso hF f
  let Ng := inverseCounitNaturalityIso hF g
  have hNf : Nf.hom = Kf ≫ Jf.hom := rfl
  have hNg : Ng.hom = Kg ≫ Jg.hom := rfl
  have e₀ : v₀ ≫ Ng.hom = v₀ ≫ (Kg ≫ Jg.hom) :=
    congrArg (fun z => v₀ ≫ z) hNg
  have e₁ : v₀ ≫ (Kg ≫ Jg.hom) = (v₀ ≫ Kg) ≫ Jg.hom :=
    (@Category.assoc targetHom targetCategory _ _ _ _
      v₀ Kg Jg.hom).symm
  have e₂ : (v₀ ≫ Kg) ≫ Jg.hom = (Kf ≫ v₁) ≫ Jg.hom :=
    congrArg (fun z : source ⟶ afterK => z ≫ Jg.hom) hFirst
  have e₃ : (Kf ≫ v₁) ≫ Jg.hom = Kf ≫ (v₁ ≫ Jg.hom) :=
    @Category.assoc targetHom targetCategory _ _ _ _ Kf v₁ Jg.hom
  have e₄ : Kf ≫ (v₁ ≫ Jg.hom) = Kf ≫ (Jf.hom ≫ v₂) :=
    congrArg (fun z => Kf ≫ z) hSecond
  have e₅ : Kf ≫ (Jf.hom ≫ v₂) = (Kf ≫ Jf.hom) ≫ v₂ :=
    (@Category.assoc targetHom targetCategory _ _ _ _ Kf Jf.hom v₂).symm
  have e₆ : (Kf ≫ Jf.hom) ≫ v₂ = Nf.hom ≫ v₂ :=
    congrArg (fun z => z ≫ v₂) hNf.symm
  exact e₀.trans (e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆)))))

end CategoryTheory.Pseudofunctor.IsBiequivalence
