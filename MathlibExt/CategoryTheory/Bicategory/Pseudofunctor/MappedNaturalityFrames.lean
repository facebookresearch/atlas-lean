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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.NaturalityFrames
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso

/-!
# Mapped naturality through given component and map frames

The native strong transformation and its given pseudofunctors retain their
actual components, map comparisons, selected isomorphisms and full naturality
equations. These operations are defined over arbitrary bicategories, with
independent source and target universes.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wC vC uC wD vD uD wE vE uE

variable {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]
  {E : Type uE} [Bicategory.{wE, vE} E]
  {P Q : C ⥤ᵖ D} (F : D ⥤ᵖ E)
  (τ : P.comp F ⟶ Q.comp F)

/-- Two prescribed constructor images and the native source square give the mapped original NN equation. -/
theorem mapped_sourceSquare_naturality {X Y : C} {u v : X ⟶ Y} (Γ : u ⟶ v)
    (cX : P.obj X ⟶ Q.obj X) (cY : P.obj Y ⟶ Q.obj Y)
    (K : F.map cX ≅ τ.app X) (L : F.map cY ≅ τ.app Y)
    (n : P.map u ≫ cY ⟶ cX ≫ Q.map u)
    (n' : P.map v ≫ cY ⟶ cX ≫ Q.map v)
    (hn : F.map₂ n =
      (F.mapComp (P.map u) cY).hom ≫
        (sourceSquareIso τ u K L (Iso.refl (F.map (P.map u)))
          (Iso.refl (F.map (Q.map u)))).hom ≫ (F.mapComp cX (Q.map u)).inv)
    (hn' : F.map₂ n' =
      (F.mapComp (P.map v) cY).hom ≫
        (sourceSquareIso τ v K L (Iso.refl (F.map (P.map v)))
          (Iso.refl (F.map (Q.map v)))).hom ≫ (F.mapComp cX (Q.map v)).inv) :
    F.map₂ (P.map₂ Γ ▷ cY ≫ n') = F.map₂ (n ≫ cX ◁ Q.map₂ Γ) := by
  let Nu : F.map (P.map u) ≫ F.map cY ≅ F.map cX ≫ F.map (Q.map u) :=
    sourceSquareIso τ u K L (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (Q.map u)))
  let Nv : F.map (P.map v) ≫ F.map cY ≅ F.map cX ≫ F.map (Q.map v) :=
    sourceSquareIso τ v K L (Iso.refl (F.map (P.map v))) (Iso.refl (F.map (Q.map v)))
  change F.map₂ n = (F.mapComp (P.map u) cY).hom ≫ Nu.hom ≫
    (F.mapComp cX (Q.map u)).inv at hn
  change F.map₂ n' = (F.mapComp (P.map v) cY).hom ≫ Nv.hom ≫
    (F.mapComp cX (Q.map v)).inv at hn'
  have h : (((Iso.refl (F.map (P.map u))).hom ≫ F.map₂ (P.map₂ Γ) ≫
      (Iso.refl (F.map (P.map v))).inv) ▷ F.map cY) ≫ Nv.hom =
      Nu.hom ≫ F.map cX ◁ ((Iso.refl (F.map (Q.map u))).hom ≫ F.map₂ (Q.map₂ Γ) ≫
        (Iso.refl (F.map (Q.map v))).inv) :=
    sourceSquareIso_naturality (P := P.comp F) (Q := Q.comp F) τ Γ K L
      (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (P.map v)))
      (Iso.refl (F.map (Q.map u))) (Iso.refl (F.map (Q.map v)))
  have hNative : (F.map₂ (P.map₂ Γ) ▷ F.map cY) ≫ Nv.hom =
      Nu.hom ≫ F.map cX ◁ F.map₂ (Q.map₂ Γ) := by
    simpa only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id] using h
  simp only [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, hn, hn',
    Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using
    congrArg (fun γ : F.map (P.map u) ≫ F.map cY ⟶ F.map cX ≫ F.map (Q.map v) =>
      (F.mapComp (P.map u) cY).hom ≫ γ ≫
      (F.mapComp cX (Q.map v)).inv) hNative

/-- The native identity law gives the mapped original nid equation with both actual NI frames retained. -/
theorem mapped_sourceSquare_identity (X : C) (c : P.obj X ⟶ Q.obj X)
    (K : F.map c ≅ τ.app X)
    (n : P.map (𝟙 X) ≫ c ⟶ c ≫ Q.map (𝟙 X))
    (hn : F.map₂ n =
      (F.mapComp (P.map (𝟙 X)) c).hom ≫
        (sourceSquareIso τ (𝟙 X) K K (Iso.refl (F.map (P.map (𝟙 X))))
          (Iso.refl (F.map (Q.map (𝟙 X))))).hom ≫
        (F.mapComp c (Q.map (𝟙 X))).inv) :
    F.map₂ (n ≫ c ◁ (Q.mapId X).hom) =
      F.map₂ ((P.mapId X).hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv) := by
  let N : F.map (P.map (𝟙 X)) ≫ F.map c ≅ F.map c ≫ F.map (Q.map (𝟙 X)) :=
    sourceSquareIso τ (𝟙 X) K K (Iso.refl (F.map (P.map (𝟙 X))))
      (Iso.refl (F.map (Q.map (𝟙 X))))
  let PI : F.map (P.map (𝟙 X)) ≅ 𝟙 (F.obj (P.obj X)) := (P.comp F).mapId X
  let QI : F.map (Q.map (𝟙 X)) ≅ 𝟙 (F.obj (Q.obj X)) := (Q.comp F).mapId X
  change F.map₂ n = (F.mapComp (P.map (𝟙 X)) c).hom ≫ N.hom ≫
    (F.mapComp c (Q.map (𝟙 X))).inv at hn
  have hPI : PI.hom =
      F.map₂ (P.mapId X).hom ≫ (F.mapId (P.obj X)).hom := rfl
  have hQI : QI.hom =
      F.map₂ (Q.mapId X).hom ≫ (F.mapId (Q.obj X)).hom := rfl
  have hr : F.map₂ (ρ_ c).inv =
      (ρ_ (F.map c)).inv ≫ F.map c ◁ (F.mapId (Q.obj X)).inv ≫
        (F.mapComp c (𝟙 (Q.obj X))).inv := by
    simpa only [Pseudofunctor.rightUnitorRHS, Iso.trans_inv,
      whiskerLeftIso_inv, Category.assoc] using F.map₂_rightUnitor_inv c
  have hNative : N.hom ≫ F.map c ◁ QI.hom =
      PI.hom ▷ F.map c ≫ (λ_ (F.map c)).hom ≫ (ρ_ (F.map c)).inv :=
    sourceSquareIso_componentIdentity (P := P.comp F) (Q := Q.comp F) τ X K
  have h := congrArg
    (fun γ : F.map (P.map (𝟙 X)) ≫ F.map c ⟶ F.map c ≫ 𝟙 (F.obj (Q.obj X)) =>
      (F.mapComp (P.map (𝟙 X)) c).hom ≫ γ ≫
      F.map c ◁ (F.mapId (Q.obj X)).inv ≫ (F.mapComp c (𝟙 (Q.obj X))).inv)
    hNative
  simp only [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    hn, F.map₂_left_unitor, hr, Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [hPI, hQI, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Category.assoc, Bicategory.whiskerLeft_hom_inv_assoc] using h

/-- Native composition naturality gives the mapped original ncomp equation with all actual κ frames retained. -/
theorem mapped_sourceSquare_composition {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z)
    (cX : P.obj X ⟶ Q.obj X) (cY : P.obj Y ⟶ Q.obj Y) (cZ : P.obj Z ⟶ Q.obj Z)
    (K : F.map cX ≅ τ.app X) (L : F.map cY ≅ τ.app Y) (M : F.map cZ ≅ τ.app Z)
    (n : P.map u ≫ cY ⟶ cX ≫ Q.map u)
    (n' : P.map v ≫ cZ ⟶ cY ≫ Q.map v)
    (n'' : P.map (u ≫ v) ≫ cZ ⟶ cX ≫ Q.map (u ≫ v))
    (hn : F.map₂ n =
      (F.mapComp (P.map u) cY).hom ≫
        (sourceSquareIso τ u K L (Iso.refl (F.map (P.map u)))
          (Iso.refl (F.map (Q.map u)))).hom ≫ (F.mapComp cX (Q.map u)).inv)
    (hn' : F.map₂ n' =
      (F.mapComp (P.map v) cZ).hom ≫
        (sourceSquareIso τ v L M (Iso.refl (F.map (P.map v)))
          (Iso.refl (F.map (Q.map v)))).hom ≫ (F.mapComp cY (Q.map v)).inv)
    (hn'' : F.map₂ n'' =
      (F.mapComp (P.map (u ≫ v)) cZ).hom ≫
        (sourceSquareIso τ (u ≫ v) K M (Iso.refl (F.map (P.map (u ≫ v))))
          (Iso.refl (F.map (Q.map (u ≫ v))))).hom ≫
        (F.mapComp cX (Q.map (u ≫ v))).inv) :
    F.map₂ (n'' ≫ cX ◁ (Q.mapComp u v).hom) =
      F.map₂ ((P.mapComp u v).hom ▷ cZ ≫ (α_ (P.map u) (P.map v) cZ).hom ≫
        P.map u ◁ n' ≫ (α_ (P.map u) cY (Q.map v)).inv ≫
        n ▷ Q.map v ≫ (α_ cX (Q.map u) (Q.map v)).hom) := by
  let Nu : F.map (P.map u) ≫ F.map cY ≅ F.map cX ≫ F.map (Q.map u) :=
    sourceSquareIso τ u K L (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (Q.map u)))
  let Nv : F.map (P.map v) ≫ F.map cZ ≅ F.map cY ≫ F.map (Q.map v) :=
    sourceSquareIso τ v L M (Iso.refl (F.map (P.map v))) (Iso.refl (F.map (Q.map v)))
  let Nuv : F.map (P.map (u ≫ v)) ≫ F.map cZ ≅ F.map cX ≫ F.map (Q.map (u ≫ v)) :=
    sourceSquareIso τ (u ≫ v) K M (Iso.refl (F.map (P.map (u ≫ v))))
      (Iso.refl (F.map (Q.map (u ≫ v))))
  let PC : F.map (P.map (u ≫ v)) ≅ F.map (P.map u) ≫ F.map (P.map v) :=
    (P.comp F).mapComp u v
  let QC : F.map (Q.map (u ≫ v)) ≅ F.map (Q.map u) ≫ F.map (Q.map v) :=
    (Q.comp F).mapComp u v
  change F.map₂ n = (F.mapComp (P.map u) cY).hom ≫ Nu.hom ≫
    (F.mapComp cX (Q.map u)).inv at hn
  change F.map₂ n' = (F.mapComp (P.map v) cZ).hom ≫ Nv.hom ≫
    (F.mapComp cY (Q.map v)).inv at hn'
  change F.map₂ n'' = (F.mapComp (P.map (u ≫ v)) cZ).hom ≫ Nuv.hom ≫
    (F.mapComp cX (Q.map (u ≫ v))).inv at hn''
  have hPC : PC.hom =
      F.map₂ (P.mapComp u v).hom ≫ (F.mapComp (P.map u) (P.map v)).hom := rfl
  have hQC : QC.hom =
      F.map₂ (Q.mapComp u v).hom ≫ (F.mapComp (Q.map u) (Q.map v)).hom := rfl
  have hα : F.map₂ (α_ (P.map u) cY (Q.map v)).inv =
      (F.mapComp (P.map u) (cY ≫ Q.map v)).hom ≫
        F.map (P.map u) ◁ (F.mapComp cY (Q.map v)).hom ≫
        (α_ (F.map (P.map u)) (F.map cY) (F.map (Q.map v))).inv ≫
        (F.mapComp (P.map u) cY).inv ▷ F.map (Q.map v) ≫
        (F.mapComp (P.map u ≫ cY) (Q.map v)).inv := by
    simpa only [Pseudofunctor.assocRHS, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] using
      F.map₂_associator_inv (P.map u) cY (Q.map v)
  have hNative : Nuv.hom ≫ F.map cX ◁ QC.hom =
      PC.hom ▷ F.map cZ ≫ (α_ (F.map (P.map u)) (F.map (P.map v)) (F.map cZ)).hom ≫
        F.map (P.map u) ◁ Nv.hom ≫ (α_ (F.map (P.map u)) (F.map cY) (F.map (Q.map v))).inv ≫
        Nu.hom ▷ F.map (Q.map v) ≫ (α_ (F.map cX) (F.map (Q.map u)) (F.map (Q.map v))).hom :=
    sourceSquareIso_componentComposition (P := P.comp F) (Q := Q.comp F) τ u v K L M
  have h := congrArg
    (fun γ : F.map (P.map (u ≫ v)) ≫ F.map cZ ⟶
        F.map cX ≫ (F.map (Q.map u) ≫ F.map (Q.map v)) =>
      (F.mapComp (P.map (u ≫ v)) cZ).hom ≫ γ ≫
      F.map cX ◁ (F.mapComp (Q.map u) (Q.map v)).inv ≫
        (F.mapComp cX (Q.map u ≫ Q.map v)).inv)
    hNative
  simp only [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    F.map₂_associator, hα, hn, hn', hn'',
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc, Bicategory.inv_hom_whiskerRight_assoc,
    Bicategory.whiskerLeft_inv_hom_assoc]
  simpa only [hPC, hQC, Pseudofunctor.comp_map', Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight, Category.assoc, Bicategory.whiskerLeft_hom_inv_assoc] using h

/-- Native source modification naturality gives the mapped original cap equation through actual image frames. -/
theorem mapped_sourceSquare_modification {σ : P.comp F ⟶ Q.comp F} (Γ : τ ⟶ σ)
    {X Y : C} (u : X ⟶ Y)
    (cX : P.obj X ⟶ Q.obj X) (cY : P.obj Y ⟶ Q.obj Y)
    (dX : P.obj X ⟶ Q.obj X) (dY : P.obj Y ⟶ Q.obj Y)
    (K : F.map cX ≅ τ.app X) (L : F.map cY ≅ τ.app Y)
    (K' : F.map dX ≅ σ.app X) (L' : F.map dY ≅ σ.app Y)
    (mX : cX ⟶ dX) (mY : cY ⟶ dY)
    (n : P.map u ≫ cY ⟶ cX ≫ Q.map u)
    (n' : P.map u ≫ dY ⟶ dX ≫ Q.map u)
    (hmX : F.map₂ mX = K.hom ≫ Γ.as.app X ≫ K'.inv)
    (hmY : F.map₂ mY = L.hom ≫ Γ.as.app Y ≫ L'.inv)
    (hn : F.map₂ n =
      (F.mapComp (P.map u) cY).hom ≫
        (sourceSquareIso τ u K L (Iso.refl (F.map (P.map u)))
          (Iso.refl (F.map (Q.map u)))).hom ≫ (F.mapComp cX (Q.map u)).inv)
    (hn' : F.map₂ n' =
      (F.mapComp (P.map u) dY).hom ≫
        (sourceSquareIso σ u K' L' (Iso.refl (F.map (P.map u)))
          (Iso.refl (F.map (Q.map u)))).hom ≫ (F.mapComp dX (Q.map u)).inv) :
    F.map₂ (P.map u ◁ mY ≫ n') = F.map₂ (n ≫ mX ▷ Q.map u) := by
  let Nt : F.map (P.map u) ≫ F.map cY ≅ F.map cX ≫ F.map (Q.map u) :=
    sourceSquareIso τ u K L (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (Q.map u)))
  let Ns : F.map (P.map u) ≫ F.map dY ≅ F.map dX ≫ F.map (Q.map u) :=
    sourceSquareIso σ u K' L' (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (Q.map u)))
  let muX : F.map cX ⟶ F.map dX := K.hom ≫ Γ.as.app X ≫ K'.inv
  let muY : F.map cY ⟶ F.map dY := L.hom ≫ Γ.as.app Y ≫ L'.inv
  have hmXNative : F.map₂ mX = muX := hmX
  have hmYNative : F.map₂ mY = muY := hmY
  change F.map₂ n = (F.mapComp (P.map u) cY).hom ≫ Nt.hom ≫
    (F.mapComp cX (Q.map u)).inv at hn
  change F.map₂ n' = (F.mapComp (P.map u) dY).hom ≫ Ns.hom ≫
    (F.mapComp dX (Q.map u)).inv at hn'
  have hNative : F.map (P.map u) ◁ muY ≫ Ns.hom =
      Nt.hom ≫ muX ▷ F.map (Q.map u) :=
    sourceSquareIso_modification (P := P.comp F) (Q := Q.comp F) Γ u K L K' L'
      (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (Q.map u)))
  simp only [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    hmXNative, hmYNative, hn, hn', Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using
    congrArg (fun γ : F.map (P.map u) ≫ F.map cY ⟶ F.map dX ≫ F.map (Q.map u) =>
      (F.mapComp (P.map u) cY).hom ≫ γ ≫
      (F.mapComp dX (Q.map u)).inv) hNative

/-- The actual ordinary identity-transformation square retains both genuine hom identity comparisons. -/
theorem mapped_identity_naturality (P : C ⥤ᵖ D) {X Y : C} (u : X ⟶ Y) :
    F.map₂ ((ρ_ (P.map u)).hom ≫ (λ_ (P.map u)).inv) =
      (F.mapComp (P.map u) (𝟙 (P.obj Y))).hom ≫
        (sourceSquareIso (𝟙 (P.comp F)) u (F.mapId (P.obj X)) (F.mapId (P.obj Y))
          (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (P.map u)))).hom ≫
        (F.mapComp (𝟙 (P.obj X)) (P.map u)).inv := by
  let N : F.map (P.map u) ≫ F.map (𝟙 (P.obj Y)) ≅
      F.map (𝟙 (P.obj X)) ≫ F.map (P.map u) :=
    sourceSquareIso (𝟙 (P.comp F)) u (F.mapId (P.obj X)) (F.mapId (P.obj Y))
      (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (P.map u)))
  let I : F.map (P.map u) ≫ 𝟙 (F.obj (P.obj Y)) ≅
      𝟙 (F.obj (P.obj X)) ≫ F.map (P.map u) :=
    (𝟙 (P.comp F) : StrongTrans (P.comp F) (P.comp F)).naturality u
  have hI : I.hom = (ρ_ (F.map (P.map u))).hom ≫ (λ_ (F.map (P.map u))).inv := rfl
  have hIso : N = whiskerLeftIso (F.map (P.map u)) (F.mapId (P.obj Y)) ≪≫ I ≪≫
      whiskerRightIso (F.mapId (P.obj X)).symm (F.map (P.map u)) :=
    sourceSquareIso_reflMaps (𝟙 (P.comp F)) u (F.mapId (P.obj X)) (F.mapId (P.obj Y))
  have hHom := congrArg
    (fun S : F.map (P.map u) ≫ F.map (𝟙 (P.obj Y)) ≅
      F.map (𝟙 (P.obj X)) ≫ F.map (P.map u) => S.hom) hIso
  have hN : N.hom = F.map (P.map u) ◁ (F.mapId (P.obj Y)).hom ≫
      (ρ_ (F.map (P.map u))).hom ≫ (λ_ (F.map (P.map u))).inv ≫
      (F.mapId (P.obj X)).inv ▷ F.map (P.map u) := by
    simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, hI, Category.assoc] using hHom
  change F.map₂ ((ρ_ (P.map u)).hom ≫ (λ_ (P.map u)).inv) =
    (F.mapComp (P.map u) (𝟙 (P.obj Y))).hom ≫ N.hom ≫
      (F.mapComp (𝟙 (P.obj X)) (P.map u)).inv
  simp only [F.map₂_comp, F.map₂_right_unitor, F.map₂_leftUnitor_inv,
    Pseudofunctor.leftUnitorRHS, Iso.trans_inv, whiskerRightIso_inv, hN, Category.assoc]

#print axioms mapped_sourceSquare_naturality
#print axioms mapped_sourceSquare_identity
#print axioms mapped_sourceSquare_composition
#print axioms mapped_sourceSquare_modification

end CategoryTheory.Pseudofunctor.StrongTrans
