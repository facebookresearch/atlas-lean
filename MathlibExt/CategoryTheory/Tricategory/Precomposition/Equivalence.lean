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

public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Equivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.SectionCoherence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.UnderlyingGraph

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Precomposition by an internal biequivalence

In arbitrary tricategory data, precomposition by a specified internal
biequivalence is a biequivalence of the native hom-bicategories. Its inverse
is precomposition by the specified inverse one-cell. The full associator,
left unitor, and mapped fixed-factor equivalences construct both comparisons.

The proof retains the inner identity cap when comparing precomposition by
a composite with nested precomposition. All four tricategory universe
levels are independent. No higher coherence axioms are required.
-/

@[expose] public section

namespace CategoryTheory.Tricategory.Precomposition

open Bicategory Pseudofunctor TricategoryStruct
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

universe x w v u
universe wS wT vS vT uS uT

variable {T : Type u} [TricategoryStruct.{x, w, v, u} T]
  {a b c d : T}

/-- The native product section with two fixed composable one-cells. -/
private def prefixSection (f : a ⟶ b) (g : b ⟶ c) :
    (c ⟶ d) ⥤ᵖ Hom₃ T a b c d :=
  (Bicategory.Prod.sectR g (c ⟶ d)).toPseudofunctor.comp
    (Bicategory.Prod.sectR f ((b ⟶ c) × (c ⟶ d))).toPseudofunctor

/-- The left-associated restriction of the native three-factor composition pseudofunctor. -/
private def prefixLeft (f : a ⟶ b) (g : b ⟶ c) :
    (c ⟶ d) ⥤ᵖ (a ⟶ d) :=
  (prefixSection (d := d) f g).comp (compL a b c d)

/-- The native inner `mapId` cap compares the literal tensor action with native precomposition. -/
private def prefixLeftMapCap (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') :
    (prefixLeft f g).map η ≅ (preComp (f ≫ g) d).map η :=
  comp'.map₂Iso (Iso.prod (comp'.mapId (f, g)) (Iso.refl η))

/-- Only functoriality on three-cells normalizes the inner identity action. -/
private theorem prefixLeft_map₂_normalized (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} {η θ : h ⟶ h'} (m : η ⟶ θ) :
    (prefixLeft f g).map₂ m =
      (comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂
        (Prod.mkHom (𝟙 (𝟙 f ⊗ₜ 𝟙 g)) m) := by
  have hid :
      (comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c)).map₂
          (Prod.mkHom (𝟙 (𝟙 f)) (𝟙 (𝟙 g))) =
        𝟙 (𝟙 f ⊗ₜ 𝟙 g) :=
    (comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c)).map₂_id
      (Prod.mkHom (𝟙 f) (𝟙 g))
  exact congrArg
    (fun k : (𝟙 f ⊗ₜ 𝟙 g) ⟶ (𝟙 f ⊗ₜ 𝟙 g) =>
      (comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂
        (show
          (Prod.mkHom (𝟙 f ⊗ₜ 𝟙 g) η :
            ((f ≫ g, h) : (a ⟶ c) × (c ⟶ d)) ⟶ (f ≫ g, h')) ⟶
          (Prod.mkHom (𝟙 f ⊗ₜ 𝟙 g) θ :
            ((f ≫ g, h) : (a ⟶ c) × (c ⟶ d)) ⟶ (f ≫ g, h'))
          from Prod.mkHom k m)) hid

/-- The cap hom is the genuine outer image of the inner `mapId` cap. -/
private theorem prefixLeftMapCap_hom (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') :
    (prefixLeftMapCap f g η).hom =
      (comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂
        (Prod.mkHom
          ((comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c)).mapId (f, g)).hom
          (𝟙 η)) :=
  rfl

/-- Naturality of the actual left mapId cap for arbitrary target three-cells. -/
private theorem prefixLeftMapCap_naturality (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} {η θ : h ⟶ h'} (m : η ⟶ θ) :
    (prefixLeft f g).map₂ m ≫ (prefixLeftMapCap f g θ).hom =
      (prefixLeftMapCap f g η).hom ≫ (preComp (f ≫ g) d).map₂ m := by
  rw [prefixLeft_map₂_normalized, prefixLeftMapCap_hom, prefixLeftMapCap_hom]
  let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) := comp'
  let Q : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) := comp'
  let X : (a ⟶ c) × (c ⟶ d) := (f ≫ g, h)
  let Y : (a ⟶ c) × (c ⟶ d) := (f ≫ g, h')
  let qη : X ⟶ Y := Prod.mkHom (𝟙 f ⊗ₜ 𝟙 g) η
  let qθ : X ⟶ Y := Prod.mkHom (𝟙 f ⊗ₜ 𝟙 g) θ
  let iη : X ⟶ Y := Prod.mkHom (𝟙 (f ≫ g)) η
  let iθ : X ⟶ Y := Prod.mkHom (𝟙 (f ≫ g)) θ
  let qm : qη ⟶ qθ := Prod.mkHom (𝟙 (𝟙 f ⊗ₜ 𝟙 g)) m
  let capθ : qθ ⟶ iθ := Prod.mkHom (Q.mapId (f, g)).hom (𝟙 θ)
  let capη : qη ⟶ iη := Prod.mkHom (Q.mapId (f, g)).hom (𝟙 η)
  let im : iη ⟶ iθ := Prod.mkHom (𝟙 (𝟙 (f ≫ g))) m
  change P.map₂ qm ≫ P.map₂ capθ = P.map₂ capη ≫ P.map₂ im
  rw [← P.map₂_comp, ← P.map₂_comp]
  congr 1
  apply Prod.ext <;> simp [qm, capθ, capη, im]

/-- Hom projection of the native identity comparison for composed pseudofunctors. -/
private theorem native_comp_mapId_hom
    {A B C : Type v} [Bicategory.{x, w} A]
    [Bicategory.{x, w} B] [Bicategory.{x, w} C]
    (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (s : A) :
    ((F.comp G).mapId s).hom =
      G.map₂ (F.mapId s).hom ≫ (G.mapId (F.obj s)).hom :=
  rfl

/-- The nested native product section has identity mapId hom. -/
private theorem prefixSection_mapId_hom
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((prefixSection f g).mapId h).hom = 𝟙 (𝟙 (f, g, h)) := by
  let X : (b ⟶ c) × (c ⟶ d) := (g, h)
  let Y : Hom₃ T a b c d := (f, g, h)
  let S : (c ⟶ d) ⥤ᵖ ((b ⟶ c) × (c ⟶ d)) :=
    (Bicategory.Prod.sectR g (c ⟶ d)).toPseudofunctor
  let R : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ Hom₃ T a b c d :=
    (Bicategory.Prod.sectR f ((b ⟶ c) × (c ⟶ d))).toPseudofunctor
  have hs : (S.mapId h).hom = 𝟙 (𝟙 X) :=
    Bicategory.Prod.sectR_mapId_hom g (c ⟶ d) h
  have hr : (R.mapId X).hom = 𝟙 (𝟙 Y) :=
    Bicategory.Prod.sectR_mapId_hom f ((b ⟶ c) × (c ⟶ d)) X
  change ((S.comp R).mapId h).hom = 𝟙 (𝟙 Y)
  exact Eq.trans (native_comp_mapId_hom S R h)
    (Eq.trans
      (congrArg (fun m : (𝟙 X : X ⟶ X) ⟶ (𝟙 X : X ⟶ X) =>
        R.map₂ m ≫ (R.mapId X).hom) hs)
      (Eq.trans
        (Eq.trans
          (congrArg (fun m : R.map (𝟙 X) ⟶ R.map (𝟙 X) =>
            m ≫ (R.mapId X).hom) (R.map₂_id (𝟙 X)))
          (Category.id_comp _)) hr))

/-- Hom projection of the mapId comparison for left-associated three-factor composition. -/
private theorem compL_mapId_hom
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((compL a b c d).mapId (f, g, h)).hom =
      (comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂
        (Prod.mkHom
          ((comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c)).mapId (f, g)).hom
          (𝟙 (𝟙 h))) ≫
      ((comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)).mapId (f ≫ g, h)).hom := by
  let X : Hom₃ T a b c d := (f, g, h)
  let Y : ((a ⟶ b) × (b ⟶ c)) × (c ⟶ d) := ((f, g), h)
  let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) := comp'
  let Q : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) := comp'
  let U : Hom₃ T a b c d ⥤ᵖ (((a ⟶ b) × (b ⟶ c)) × (c ⟶ d)) :=
    unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)
  let V : (((a ⟶ b) × (b ⟶ c)) × (c ⟶ d)) ⥤ᵖ
      ((a ⟶ c) × (c ⟶ d)) :=
    Q.prodMap (Pseudofunctor.id (c ⟶ d))
  let C := V.comp P
  have hu : (U.mapId X).hom = 𝟙 (𝟙 Y) :=
    unassoc_mapId_hom' (a ⟶ b) (b ⟶ c) (c ⟶ d) X
  change ((U.comp C).mapId X).hom = _
  exact Eq.trans (native_comp_mapId_hom U C X)
    (Eq.trans
      (congrArg (fun m : (𝟙 Y : Y ⟶ Y) ⟶ (𝟙 Y : Y ⟶ Y) =>
        C.map₂ m ≫ (C.mapId Y).hom) hu)
      (Eq.trans
        (Eq.trans
          (congrArg (fun m : C.map (𝟙 Y) ⟶ C.map (𝟙 Y) =>
            m ≫ (C.mapId Y).hom) (C.map₂_id (𝟙 Y)))
          (Category.id_comp _))
        (native_comp_mapId_hom V P Y)))

/-- Native precomposition has only the outer mapId comparison. -/
private theorem preComp_mapId_hom
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((preComp (f ≫ g) d).mapId h).hom =
      ((comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)).mapId (f ≫ g, h)).hom := by
  let X : (a ⟶ c) × (c ⟶ d) := (f ≫ g, h)
  let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) := comp'
  let S : (c ⟶ d) ⥤ᵖ ((a ⟶ c) × (c ⟶ d)) :=
    (Bicategory.Prod.sectR (f ≫ g) (c ⟶ d)).toPseudofunctor
  have hs : (S.mapId h).hom = 𝟙 (𝟙 X) :=
    Bicategory.Prod.sectR_mapId_hom (f ≫ g) (c ⟶ d) h
  change ((S.comp P).mapId h).hom = (P.mapId X).hom
  exact Eq.trans (native_comp_mapId_hom S P h)
    (Eq.trans
      (congrArg (fun m : (𝟙 X : X ⟶ X) ⟶ (𝟙 X : X ⟶ X) =>
        P.map₂ m ≫ (P.mapId X).hom) hs)
      (Eq.trans
        (congrArg (fun m : P.map (𝟙 X) ⟶ P.map (𝟙 X) =>
          m ≫ (P.mapId X).hom) (P.map₂_id (𝟙 X)))
        (Category.id_comp _)))

/-- The left restriction retains the genuine inner mapId cap. -/
private theorem prefixLeft_mapId_hom
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((prefixLeft f g).mapId h).hom =
      (comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂
        (Prod.mkHom
          ((comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c)).mapId (f, g)).hom
          (𝟙 (𝟙 h))) ≫
      ((comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)).mapId (f ≫ g, h)).hom := by
  let X : Hom₃ T a b c d := (f, g, h)
  let S : (c ⟶ d) ⥤ᵖ Hom₃ T a b c d := prefixSection f g
  let R : Hom₃ T a b c d ⥤ᵖ (a ⟶ d) := compL a b c d
  have hs : (S.mapId h).hom = 𝟙 (𝟙 X) := prefixSection_mapId_hom f g h
  change ((S.comp R).mapId h).hom = _
  exact Eq.trans (native_comp_mapId_hom S R h)
    (Eq.trans
      (congrArg (fun m : (𝟙 X : X ⟶ X) ⟶ (𝟙 X : X ⟶ X) =>
        R.map₂ m ≫ (R.mapId X).hom) hs)
      (Eq.trans
        (Eq.trans
          (congrArg (fun m : R.map (𝟙 X) ⟶ R.map (𝟙 X) =>
            m ≫ (R.mapId X).hom) (R.map₂_id (𝟙 X)))
          (Category.id_comp _))
        (compL_mapId_hom f g h)))

/-- The genuine mapId cap agrees with the full native identity comparison. -/
private theorem prefixLeftMapCap_identity
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (prefixLeftMapCap f g (𝟙 h)).hom ≫
        ((preComp (f ≫ g) d).mapId h).hom =
      ((prefixLeft f g).mapId h).hom := by
  rw [preComp_mapId_hom, prefixLeft_mapId_hom]
  rfl

/-- Generic identity-cap composition for an arbitrary pseudofunctor. -/
private theorem mapId_cap_composition
    {S : Type uS} [Bicategory.{wS, vS} S]
    {U : Type uT} [Bicategory.{wT, vT} U]
    (Q : S ⥤ᵖ U) (I : S) :
    let i : I ⟶ I := 𝟙 I
    let q : Q.obj I ⟶ Q.obj I := Q.map i
    let e : Q.obj I ⟶ Q.obj I := 𝟙 (Q.obj I)
    let u : q ⟶ e := (Q.mapId I).hom
    let s : q ⟶ q ≫ q :=
      Q.map₂ (ρ_ i).inv ≫ (Q.mapComp i i).hom
    s ≫ (q ◁ u) ≫ (u ▷ e) = u ≫ (ρ_ e).inv := by
  dsimp only
  let i : I ⟶ I := 𝟙 I
  let q : Q.obj I ⟶ Q.obj I := Q.map i
  let e : Q.obj I ⟶ Q.obj I := 𝟙 (Q.obj I)
  let u : q ⟶ e := (Q.mapId I).hom
  let s : q ⟶ q ≫ q :=
    Q.map₂ (ρ_ i).inv ≫ (Q.mapComp i i).hom
  have hunit : s ≫ q ◁ u = (ρ_ q).inv := by
    change (Q.map₂ (ρ_ i).inv ≫ (Q.mapComp i i).hom) ≫
        q ◁ u = (ρ_ q).inv
    rw [Q.map₂_rightUnitor_inv]
    simp only [Iso.trans_inv, Bicategory.whiskerLeftIso_inv, Category.assoc]
    change (ρ_ q).inv ≫ q ◁ (Q.mapId I).inv ≫
        (Q.mapComp i i).inv ≫ (Q.mapComp i i).hom ≫
        q ◁ (Q.mapId I).hom = (ρ_ q).inv
    simp only [Iso.inv_hom_id_assoc,
      Bicategory.whiskerLeft_inv_hom, Category.comp_id]
  change s ≫ q ◁ u ≫ u ▷ e = u ≫ (ρ_ e).inv
  exact Eq.trans (Category.assoc s (q ◁ u) (u ▷ e)).symm
    (Eq.trans
      (congrArg (fun z => z ≫ u ▷ e) hunit)
      (Bicategory.rightUnitor_inv_naturality u).symm)

/-- The actual nested product-section compositor retains both right-unitor inverses. -/
private theorem prefixSection_mapComp_hom (f : a ⟶ b) (g : b ⟶ c)
    {h h' h'' : c ⟶ d} (η : h ⟶ h') (θ : h' ⟶ h'') :
    ((prefixSection f g).mapComp η θ).hom =
      Prod.mkHom (ρ_ (𝟙 f)).inv
        (Prod.mkHom (ρ_ (𝟙 g)).inv (𝟙 (η ≫ θ))) := by
  let S : (c ⟶ d) ⥤ᵖ ((b ⟶ c) × (c ⟶ d)) :=
    (Bicategory.Prod.sectR g (c ⟶ d)).toPseudofunctor
  let R : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ Hom₃ T a b c d :=
    (Bicategory.Prod.sectR f ((b ⟶ c) × (c ⟶ d))).toPseudofunctor
  let E : ((g, h) : (b ⟶ c) × (c ⟶ d)) ⟶ (g, h') := Prod.mkHom (𝟙 g) η
  let D : ((g, h') : (b ⟶ c) × (c ⟶ d)) ⟶ (g, h'') := Prod.mkHom (𝟙 g) θ
  let M :
      (Prod.mkHom (𝟙 g) (η ≫ θ) :
        ((g, h) : (b ⟶ c) × (c ⟶ d)) ⟶ (g, h'')) ⟶ E ≫ D :=
    Prod.mkHom (ρ_ (𝟙 g)).inv (𝟙 (η ≫ θ))
  change ((S.comp R).mapComp η θ).hom = Prod.mkHom (ρ_ (𝟙 f)).inv M
  refine Eq.trans (comp_mapComp_hom_component S R η θ) ?_
  change Prod.mkHom (𝟙 (𝟙 f)) M ≫
      Prod.mkHom (ρ_ (𝟙 f)).inv (𝟙 (E ≫ D)) =
    Prod.mkHom (ρ_ (𝟙 f)).inv M
  apply Prod.ext
  · exact Category.id_comp _
  · exact Category.comp_id _

/-- The left restriction compositor retains the image of both native section caps. -/
private theorem prefixLeft_mapComp_hom (f : a ⟶ b) (g : b ⟶ c)
    {h h' h'' : c ⟶ d} (η : h ⟶ h') (θ : h' ⟶ h'') :
    let I : (a ⟶ b) × (b ⟶ c) := (f, g)
    let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) := comp'
    let Q : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) := comp'
    let i : I ⟶ I := 𝟙 I
    let q : (f ≫ g) ⟶ (f ≫ g) := 𝟙 f ⊗ₜ 𝟙 g
    let s : q ⟶ q ≫ q := Q.map₂ (ρ_ i).inv ≫ (Q.mapComp i i).hom
    ((prefixLeft f g).mapComp η θ).hom =
      P.map₂ (show
        (Prod.mkHom q (η ≫ θ) :
          ((f ≫ g, h) : (a ⟶ c) × (c ⟶ d)) ⟶ (f ≫ g, h'')) ⟶
        (Prod.mkHom q η :
          ((f ≫ g, h) : (a ⟶ c) × (c ⟶ d)) ⟶ (f ≫ g, h')) ≫
        (Prod.mkHom q θ :
          ((f ≫ g, h') : (a ⟶ c) × (c ⟶ d)) ⟶ (f ≫ g, h''))
        from Prod.mkHom s (𝟙 (η ≫ θ))) ≫
      (P.mapComp (Prod.mkHom q η) (Prod.mkHom q θ)).hom := by
  let I : (a ⟶ b) × (b ⟶ c) := (f, g)
  let X : Hom₃ T a b c d := (f, g, h)
  let Y : Hom₃ T a b c d := (f, g, h')
  let Z : Hom₃ T a b c d := (f, g, h'')
  let OX : (a ⟶ c) × (c ⟶ d) := (f ≫ g, h)
  let OY : (a ⟶ c) × (c ⟶ d) := (f ≫ g, h')
  let OZ : (a ⟶ c) × (c ⟶ d) := (f ≫ g, h'')
  let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) := comp'
  let Q : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) := comp'
  let S : (c ⟶ d) ⥤ᵖ Hom₃ T a b c d := prefixSection f g
  let C : Hom₃ T a b c d ⥤ᵖ (a ⟶ d) := compL a b c d
  let F : (c ⟶ d) ⥤ᵖ (a ⟶ d) := prefixLeft f g
  let i : I ⟶ I := 𝟙 I
  let q : (f ≫ g) ⟶ (f ≫ g) := 𝟙 f ⊗ₜ 𝟙 g
  let r : (f ≫ g) ⟶ (f ≫ g) := Q.map (i ≫ i)
  let s : q ⟶ q ≫ q := Q.map₂ (ρ_ i).inv ≫ (Q.mapComp i i).hom
  let Aη : X ⟶ Y := Prod.mkHom (𝟙 f) (Prod.mkHom (𝟙 g) η)
  let Aθ : Y ⟶ Z := Prod.mkHom (𝟙 f) (Prod.mkHom (𝟙 g) θ)
  let Acomp : X ⟶ Z := Prod.mkHom (𝟙 f) (Prod.mkHom (𝟙 g) (η ≫ θ))
  let Bcap : Acomp ⟶ Aη ≫ Aθ :=
    Prod.mkHom (ρ_ (𝟙 f)).inv (Prod.mkHom (ρ_ (𝟙 g)).inv (𝟙 (η ≫ θ)))
  let qη : OX ⟶ OY := Prod.mkHom q η
  let qθ : OY ⟶ OZ := Prod.mkHom q θ
  let qcomp : OX ⟶ OZ := Prod.mkHom q (η ≫ θ)
  let rcomp : OX ⟶ OZ := Prod.mkHom r (η ≫ θ)
  let m1 : qcomp ⟶ rcomp := Prod.mkHom (Q.map₂ (ρ_ i).inv) (𝟙 (η ≫ θ))
  let m2 : rcomp ⟶ qη ≫ qθ := Prod.mkHom (Q.mapComp i i).hom (𝟙 (η ≫ θ))
  let M : qcomp ⟶ qη ≫ qθ := Prod.mkHom s (𝟙 (η ≫ θ))
  let Pc : P.map (qη ≫ qθ) ⟶ P.map qη ≫ P.map qθ :=
    (P.mapComp qη qθ).hom
  have hS : (S.mapComp η θ).hom = Bcap := prefixSection_mapComp_hom f g η θ
  have h1 : C.map₂ (S.mapComp η θ).hom = P.map₂ m1 :=
    Eq.trans
      (congrArg (fun k : Acomp ⟶ Aη ≫ Aθ => C.map₂ k) hS)
      (compL_map₂_component Bcap)
  have h2 : (C.mapComp Aη Aθ).hom = P.map₂ m2 ≫ Pc :=
    compL_mapComp_hom_component Aη Aθ
  have h0 : (F.mapComp η θ).hom = P.map₂ m1 ≫ P.map₂ m2 ≫ Pc :=
    Eq.trans (comp_mapComp_hom_component S C η θ)
      (Eq.trans
        (congrArg (fun k : C.map Acomp ⟶ C.map (Aη ≫ Aθ) =>
          k ≫ (C.mapComp Aη Aθ).hom) h1)
        (congrArg (fun k : C.map (Aη ≫ Aθ) ⟶ C.map Aη ≫ C.map Aθ =>
          P.map₂ m1 ≫ k) h2))
  have hp : m1 ≫ m2 = M := by
    apply Prod.ext
    · rfl
    · exact Category.id_comp _
  have hm : P.map₂ m1 ≫ P.map₂ m2 = P.map₂ M :=
    Eq.trans (P.map₂_comp m1 m2).symm
      (congrArg (fun k : qcomp ⟶ qη ≫ qθ => P.map₂ k) hp)
  change (F.mapComp η θ).hom = P.map₂ M ≫ Pc
  exact Eq.trans h0
    (Eq.trans (Category.assoc (P.map₂ m1) (P.map₂ m2) Pc).symm
      (congrArg (fun k : P.map qcomp ⟶ P.map (qη ≫ qθ) => k ≫ Pc) hm))

/-- The native precomposition compositor retains its fixed right-unitor cap. -/
private theorem preComp_prefix_mapComp_hom (f : a ⟶ b) (g : b ⟶ c)
    {h h' h'' : c ⟶ d} (η : h ⟶ h') (θ : h' ⟶ h'') :
    let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) := comp'
    ((preComp (f ≫ g) d).mapComp η θ).hom =
      P.map₂ (show
        (Prod.mkHom (𝟙 (f ≫ g)) (η ≫ θ) :
          ((f ≫ g, h) : (a ⟶ c) × (c ⟶ d)) ⟶ (f ≫ g, h'')) ⟶
        (Prod.mkHom (𝟙 (f ≫ g)) η :
          ((f ≫ g, h) : (a ⟶ c) × (c ⟶ d)) ⟶ (f ≫ g, h')) ≫
        (Prod.mkHom (𝟙 (f ≫ g)) θ :
          ((f ≫ g, h') : (a ⟶ c) × (c ⟶ d)) ⟶ (f ≫ g, h''))
        from Prod.mkHom (ρ_ (𝟙 (f ≫ g))).inv (𝟙 (η ≫ θ))) ≫
      (P.mapComp (Prod.mkHom (𝟙 (f ≫ g)) η)
        (Prod.mkHom (𝟙 (f ≫ g)) θ)).hom := by
  let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) := comp'
  let S : (c ⟶ d) ⥤ᵖ ((a ⟶ c) × (c ⟶ d)) :=
    (Bicategory.Prod.sectR (f ≫ g) (c ⟶ d)).toPseudofunctor
  exact comp_mapComp_hom_component S P η θ

/-- The complete mapId-cap composition law, retaining every inner and outer pseudofunctor cap. -/
private theorem prefixLeftMapCap_composition (f : a ⟶ b) (g : b ⟶ c)
    {h h' h'' : c ⟶ d} (η : h ⟶ h') (θ : h' ⟶ h'') :
    (prefixLeftMapCap f g (η ≫ θ)).hom ≫
        ((preComp (f ≫ g) d).mapComp η θ).hom =
      ((prefixLeft f g).mapComp η θ).hom ≫
        (prefixLeft f g).map η ◁ (prefixLeftMapCap f g θ).hom ≫
        (prefixLeftMapCap f g η).hom ▷ (preComp (f ≫ g) d).map θ := by
  let I : (a ⟶ b) × (b ⟶ c) := (f, g)
  let X : (a ⟶ c) × (c ⟶ d) := (f ≫ g, h)
  let Y : (a ⟶ c) × (c ⟶ d) := (f ≫ g, h')
  let Z : (a ⟶ c) × (c ⟶ d) := (f ≫ g, h'')
  let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) := comp'
  let Q : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) := comp'
  let F : (c ⟶ d) ⥤ᵖ (a ⟶ d) := prefixLeft f g
  let G : (c ⟶ d) ⥤ᵖ (a ⟶ d) := preComp (f ≫ g) d
  let i : I ⟶ I := 𝟙 I
  let q : (f ≫ g) ⟶ (f ≫ g) := 𝟙 f ⊗ₜ 𝟙 g
  let u : q ⟶ 𝟙 (f ≫ g) := (Q.mapId I).hom
  let s : q ⟶ q ≫ q := Q.map₂ (ρ_ i).inv ≫ (Q.mapComp i i).hom
  let qη : X ⟶ Y := Prod.mkHom q η
  let qθ : Y ⟶ Z := Prod.mkHom q θ
  let qcomp : X ⟶ Z := Prod.mkHom q (η ≫ θ)
  let iη : X ⟶ Y := Prod.mkHom (𝟙 (f ≫ g)) η
  let iθ : Y ⟶ Z := Prod.mkHom (𝟙 (f ≫ g)) θ
  let icomp : X ⟶ Z := Prod.mkHom (𝟙 (f ≫ g)) (η ≫ θ)
  let capη : qη ⟶ iη := Prod.mkHom u (𝟙 η)
  let capθ : qθ ⟶ iθ := Prod.mkHom u (𝟙 θ)
  let capcomp : qcomp ⟶ icomp := Prod.mkHom u (𝟙 (η ≫ θ))
  let Mf : qcomp ⟶ qη ≫ qθ := Prod.mkHom s (𝟙 (η ≫ θ))
  let Mg : icomp ⟶ iη ≫ iθ :=
    Prod.mkHom (ρ_ (𝟙 (f ≫ g))).inv (𝟙 (η ≫ θ))
  let Hr : qη ≫ qθ ⟶ qη ≫ iθ := qη ◁ capθ
  let Hl : qη ≫ iθ ⟶ iη ≫ iθ := capη ▷ iθ
  let Qc : P.map (qη ≫ qθ) ⟶ P.map qη ≫ P.map qθ :=
    (P.mapComp qη qθ).hom
  let Mc : P.map (qη ≫ iθ) ⟶ P.map qη ≫ P.map iθ :=
    (P.mapComp qη iθ).hom
  let Ic : P.map (iη ≫ iθ) ⟶ P.map iη ≫ P.map iθ :=
    (P.mapComp iη iθ).hom
  let wr : P.map qη ≫ P.map qθ ⟶ P.map qη ≫ P.map iθ :=
    P.map qη ◁ P.map₂ capθ
  let wl : P.map qη ≫ P.map iθ ⟶ P.map iη ≫ P.map iθ :=
    P.map₂ capη ▷ P.map iθ
  have hF : (F.mapComp η θ).hom = P.map₂ Mf ≫ Qc :=
    prefixLeft_mapComp_hom f g η θ
  have hG : (G.mapComp η θ).hom = P.map₂ Mg ≫ Ic :=
    preComp_prefix_mapComp_hom f g η θ
  have hR : Qc ≫ wr = P.map₂ Hr ≫ Mc :=
    (P.toOplax.mapComp_naturality_right qη capθ).symm
  have hL : Mc ≫ wl = P.map₂ Hl ≫ Ic :=
    (P.toOplax.mapComp_naturality_left capη iθ).symm
  have hNat : Qc ≫ wr ≫ wl = P.map₂ Hr ≫ P.map₂ Hl ≫ Ic :=
    Eq.trans (Category.assoc Qc wr wl).symm
      (Eq.trans
        (congrArg (fun k : P.map (qη ≫ qθ) ⟶ P.map qη ≫ P.map iθ =>
          k ≫ wl) hR)
        (Eq.trans (Category.assoc (P.map₂ Hr) Mc wl)
          (congrArg (fun k : P.map (qη ≫ iθ) ⟶ P.map iη ≫ P.map iθ =>
            P.map₂ Hr ≫ k) hL)))
  have hp : capcomp ≫ Mg = Mf ≫ Hr ≫ Hl := by
    apply Prod.ext
    · change u ≫ (ρ_ (𝟙 (f ≫ g))).inv =
        s ≫ q ◁ u ≫ u ▷ 𝟙 (f ≫ g)
      exact (mapId_cap_composition Q I).symm
    · change 𝟙 (η ≫ θ) ≫ 𝟙 (η ≫ θ) =
        𝟙 (η ≫ θ) ≫ η ◁ 𝟙 θ ≫ 𝟙 η ▷ θ
      simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp]
  have hMap : P.map₂ capcomp ≫ P.map₂ Mg =
      P.map₂ Mf ≫ P.map₂ Hr ≫ P.map₂ Hl :=
    Eq.trans (P.map₂_comp capcomp Mg).symm
      (Eq.trans (congrArg (fun k : qcomp ⟶ iη ≫ iθ => P.map₂ k) hp)
        (P.map₂_comp_three Mf Hr Hl).symm)
  have hAssoc :
      (P.map₂ Mf ≫ P.map₂ Hr ≫ P.map₂ Hl) ≫ Ic =
        P.map₂ Mf ≫ P.map₂ Hr ≫ P.map₂ Hl ≫ Ic := by
    simp only [Category.assoc]
  have hPaste :
      P.map₂ capcomp ≫ P.map₂ Mg ≫ Ic =
        P.map₂ Mf ≫ Qc ≫ wr ≫ wl :=
    Eq.trans (Category.assoc (P.map₂ capcomp) (P.map₂ Mg) Ic).symm
      (Eq.trans
        (congrArg (fun k : P.map qcomp ⟶ P.map (iη ≫ iθ) => k ≫ Ic) hMap)
        (Eq.trans hAssoc
          (congrArg (fun k : P.map (qη ≫ qθ) ⟶ P.map iη ≫ P.map iθ =>
            P.map₂ Mf ≫ k) hNat.symm)))
  have hLhs :
      (prefixLeftMapCap f g (η ≫ θ)).hom ≫ (G.mapComp η θ).hom =
        P.map₂ capcomp ≫ P.map₂ Mg ≫ Ic :=
    congrArg (fun k : P.map icomp ⟶ P.map iη ≫ P.map iθ =>
      P.map₂ capcomp ≫ k) hG
  have hRhs :
      (F.mapComp η θ).hom ≫
          F.map η ◁ (prefixLeftMapCap f g θ).hom ≫
          (prefixLeftMapCap f g η).hom ▷ G.map θ =
        P.map₂ Mf ≫ Qc ≫ wr ≫ wl :=
    Eq.trans
      (congrArg (fun k : P.map qcomp ⟶ P.map qη ≫ P.map qθ =>
        k ≫ wr ≫ wl) hF)
      (Category.assoc (P.map₂ Mf) Qc (wr ≫ wl))
  exact Eq.trans hLhs (Eq.trans hPaste hRhs.symm)

/-- Identity-component framing of the checked native mapId cap. -/
private def prefixCollapseNat (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') :
    (prefixLeft f g).map η ≫ 𝟙 ((f ≫ g) ≫ h') ≅
      𝟙 ((f ≫ g) ≫ h) ≫ (preComp (f ≫ g) d).map η :=
  ρ_ ((prefixLeft f g).map η) ≪≫ prefixLeftMapCap f g η ≪≫
    (λ_ ((preComp (f ≫ g) d).map η)).symm

/-- Hom projection of the framed native mapId cap. -/
private theorem prefixCollapseNat_hom (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') :
    (prefixCollapseNat f g η).hom =
      (ρ_ ((prefixLeft f g).map η)).hom ≫ (prefixLeftMapCap f g η).hom ≫
        (λ_ ((preComp (f ≫ g) d).map η)).inv :=
  rfl

/-- The common identity-component compositor frame for arbitrary native isomorphisms. -/
private theorem nativeCapCompositionFrame
    {C : Type v} [Bicategory.{x, w} C] {X Y Z : C}
    (A A' : X ⟶ Y) (B B' : Y ⟶ Z) (ca : A ≅ A') (cb : B ≅ B') :
    (ρ_ (A ≫ B)).hom ≫ A ◁ cb.hom ≫ ca.hom ▷ B' ≫ (λ_ (A' ≫ B')).inv =
      (α_ A B (𝟙 Z)).hom ≫ A ◁ ((ρ_ B).hom ≫ cb.hom ≫ (λ_ B').inv) ≫
        (α_ A (𝟙 Y) B').inv ≫ ((ρ_ A).hom ≫ ca.hom ≫ (λ_ A').inv) ▷ B' ≫
        (α_ (𝟙 X) A' B').hom := by
  bicategory

/-- Three-cell naturality of the framed native mapId cap. -/
private theorem prefixCollapseNat_naturality (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} {η θ : h ⟶ h'} (m : η ⟶ θ) :
    (prefixLeft f g).map₂ m ▷ 𝟙 ((f ≫ g) ≫ h') ≫
        (prefixCollapseNat f g θ).hom =
      (prefixCollapseNat f g η).hom ≫
        𝟙 ((f ≫ g) ≫ h) ◁ (preComp (f ≫ g) d).map₂ m := by
  let X : a ⟶ d := (f ≫ g) ≫ h
  let Y : a ⟶ d := (f ≫ g) ≫ h'
  let F : (c ⟶ d) ⥤ᵖ (a ⟶ d) := prefixLeft f g
  let G : (c ⟶ d) ⥤ᵖ (a ⟶ d) := preComp (f ≫ g) d
  let A : X ⟶ Y := F.map η
  let B : X ⟶ Y := F.map θ
  let A' : X ⟶ Y := G.map η
  let B' : X ⟶ Y := G.map θ
  let M : A ⟶ B := F.map₂ m
  let N : A' ⟶ B' := G.map₂ m
  let ca : A ≅ A' := prefixLeftMapCap f g η
  let cb : B ≅ B' := prefixLeftMapCap f g θ
  have hR : M ▷ 𝟙 Y ≫ (ρ_ B).hom = (ρ_ A).hom ≫ M :=
    rightUnitor_naturality M
  have hC : M ≫ cb.hom = ca.hom ≫ N :=
    prefixLeftMapCap_naturality f g m
  have hL : N ≫ (λ_ B').inv = (λ_ A').inv ≫ 𝟙 X ◁ N :=
    leftUnitor_inv_naturality N
  have hCPost : M ≫ cb.hom ≫ (λ_ B').inv =
      ca.hom ≫ N ≫ (λ_ B').inv :=
    Eq.trans (Category.assoc M cb.hom (λ_ B').inv).symm
      (Eq.trans
        (congrArg (fun k : A ⟶ B' => k ≫ (λ_ B').inv) hC)
        (Category.assoc ca.hom N (λ_ B').inv))
  simp only [prefixCollapseNat_hom]
  change M ▷ 𝟙 Y ≫ (ρ_ B).hom ≫ cb.hom ≫ (λ_ B').inv =
    ((ρ_ A).hom ≫ ca.hom ≫ (λ_ A').inv) ≫ 𝟙 X ◁ N
  simp only [Category.assoc]
  exact Eq.trans
    (Category.assoc (M ▷ 𝟙 Y) (ρ_ B).hom (cb.hom ≫ (λ_ B').inv)).symm
    (Eq.trans
      (congrArg (fun k : A ≫ 𝟙 Y ⟶ B => k ≫ cb.hom ≫ (λ_ B').inv) hR)
      (Eq.trans (Category.assoc (ρ_ A).hom M (cb.hom ≫ (λ_ B').inv))
        (Eq.trans
          (congrArg (fun k : A ⟶ 𝟙 X ≫ B' => (ρ_ A).hom ≫ k) hCPost)
          (congrArg
            (fun k : A' ⟶ 𝟙 X ≫ B' => (ρ_ A).hom ≫ ca.hom ≫ k) hL))))

/-- Identity compatibility of the framed native mapId cap. -/
private theorem prefixCollapseNat_id (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (prefixCollapseNat f g (𝟙 h)).hom ≫
        𝟙 ((f ≫ g) ≫ h) ◁ ((preComp (f ≫ g) d).mapId h).hom =
      ((prefixLeft f g).mapId h).hom ▷ 𝟙 ((f ≫ g) ≫ h) ≫
        (λ_ (𝟙 ((f ≫ g) ≫ h))).hom ≫
        (ρ_ (𝟙 ((f ≫ g) ≫ h))).inv := by
  let X : a ⟶ d := (f ≫ g) ≫ h
  let I : X ⟶ X := 𝟙 X
  let F : (c ⟶ d) ⥤ᵖ (a ⟶ d) := prefixLeft f g
  let G : (c ⟶ d) ⥤ᵖ (a ⟶ d) := preComp (f ≫ g) d
  let V : X ⟶ X := F.map (𝟙 h)
  let W : X ⟶ X := G.map (𝟙 h)
  let Uf : V ⟶ I := (F.mapId h).hom
  let Ug : W ⟶ I := (G.mapId h).hom
  let cc : V ≅ W := prefixLeftMapCap f g (𝟙 h)
  have hL : (λ_ W).inv ≫ I ◁ Ug = Ug ≫ (λ_ I).inv :=
    (leftUnitor_inv_naturality Ug).symm
  have hC : cc.hom ≫ Ug = Uf := prefixLeftMapCap_identity f g h
  have hR : (ρ_ V).hom ≫ Uf = Uf ▷ I ≫ (ρ_ I).hom :=
    (rightUnitor_naturality Uf).symm
  have hCPost : cc.hom ≫ Ug ≫ (λ_ I).inv = Uf ≫ (λ_ I).inv :=
    Eq.trans (Category.assoc cc.hom Ug (λ_ I).inv).symm
      (congrArg (fun k : V ⟶ I => k ≫ (λ_ I).inv) hC)
  have hI : (ρ_ I).hom ≫ (λ_ I).inv = (λ_ I).hom ≫ (ρ_ I).inv := by
    dsimp only [I]
    simp only [unitors_equal, unitors_inv_equal]
  simp only [prefixCollapseNat_hom]
  change ((ρ_ V).hom ≫ cc.hom ≫ (λ_ W).inv) ≫ I ◁ Ug =
    Uf ▷ I ≫ (λ_ I).hom ≫ (ρ_ I).inv
  simp only [Category.assoc]
  exact Eq.trans
    (congrArg (fun k : W ⟶ I ≫ I => (ρ_ V).hom ≫ cc.hom ≫ k) hL)
    (Eq.trans
      (congrArg (fun k : V ⟶ I ≫ I => (ρ_ V).hom ≫ k) hCPost)
      (Eq.trans (Category.assoc (ρ_ V).hom Uf (λ_ I).inv).symm
        (Eq.trans
          (congrArg (fun k : V ≫ I ⟶ I => k ≫ (λ_ I).inv) hR)
          (Eq.trans (Category.assoc (Uf ▷ I) (ρ_ I).hom (λ_ I).inv)
            (congrArg (fun k : I ≫ I ⟶ I ≫ I => Uf ▷ I ≫ k) hI)))))

/-- Composition compatibility of the framed native mapId cap. -/
private theorem prefixCollapseNat_comp (f : a ⟶ b) (g : b ⟶ c)
    {h h' h'' : c ⟶ d} (η : h ⟶ h') (θ : h' ⟶ h'') :
    (prefixCollapseNat f g (η ≫ θ)).hom ≫
        𝟙 ((f ≫ g) ≫ h) ◁ ((preComp (f ≫ g) d).mapComp η θ).hom =
      ((prefixLeft f g).mapComp η θ).hom ▷ 𝟙 ((f ≫ g) ≫ h'') ≫
        (α_ ((prefixLeft f g).map η) ((prefixLeft f g).map θ)
          (𝟙 ((f ≫ g) ≫ h''))).hom ≫
        (prefixLeft f g).map η ◁ (prefixCollapseNat f g θ).hom ≫
        (α_ ((prefixLeft f g).map η) (𝟙 ((f ≫ g) ≫ h'))
          ((preComp (f ≫ g) d).map θ)).inv ≫
        (prefixCollapseNat f g η).hom ▷ (preComp (f ≫ g) d).map θ ≫
        (α_ (𝟙 ((f ≫ g) ≫ h)) ((preComp (f ≫ g) d).map η)
          ((preComp (f ≫ g) d).map θ)).hom := by
  let X : a ⟶ d := (f ≫ g) ≫ h
  let Y : a ⟶ d := (f ≫ g) ≫ h'
  let Z : a ⟶ d := (f ≫ g) ≫ h''
  let IX : X ⟶ X := 𝟙 X
  let IY : Y ⟶ Y := 𝟙 Y
  let IZ : Z ⟶ Z := 𝟙 Z
  let F : (c ⟶ d) ⥤ᵖ (a ⟶ d) := prefixLeft f g
  let G : (c ⟶ d) ⥤ᵖ (a ⟶ d) := preComp (f ≫ g) d
  let A : X ⟶ Y := F.map η
  let B : Y ⟶ Z := F.map θ
  let A' : X ⟶ Y := G.map η
  let B' : Y ⟶ Z := G.map θ
  let V : X ⟶ Z := F.map (η ≫ θ)
  let W : X ⟶ Z := G.map (η ≫ θ)
  let Cf : V ⟶ A ≫ B := (F.mapComp η θ).hom
  let Cg : W ⟶ A' ≫ B' := (G.mapComp η θ).hom
  let ca : A ≅ A' := prefixLeftMapCap f g η
  let cb : B ≅ B' := prefixLeftMapCap f g θ
  let cc : V ≅ W := prefixLeftMapCap f g (η ≫ θ)
  have hL : (λ_ W).inv ≫ IX ◁ Cg = Cg ≫ (λ_ (A' ≫ B')).inv :=
    (leftUnitor_inv_naturality Cg).symm
  have hC : cc.hom ≫ Cg =
      Cf ≫ A ◁ cb.hom ≫ ca.hom ▷ B' :=
    prefixLeftMapCap_composition f g η θ
  have hR : (ρ_ V).hom ≫ Cf = Cf ▷ IZ ≫ (ρ_ (A ≫ B)).hom :=
    (rightUnitor_naturality Cf).symm
  have hAssoc :
      (Cf ≫ A ◁ cb.hom ≫ ca.hom ▷ B') ≫ (λ_ (A' ≫ B')).inv =
        Cf ≫ A ◁ cb.hom ≫ ca.hom ▷ B' ≫ (λ_ (A' ≫ B')).inv := by
    simp only [Category.assoc]
  have hCPost :
      cc.hom ≫ Cg ≫ (λ_ (A' ≫ B')).inv =
        Cf ≫ A ◁ cb.hom ≫ ca.hom ▷ B' ≫ (λ_ (A' ≫ B')).inv :=
    Eq.trans (Category.assoc cc.hom Cg (λ_ (A' ≫ B')).inv).symm
      (Eq.trans
        (congrArg
          (fun k : V ⟶ A' ≫ B' => k ≫ (λ_ (A' ≫ B')).inv) hC)
        hAssoc)
  have hFrame :
      (ρ_ (A ≫ B)).hom ≫ A ◁ cb.hom ≫ ca.hom ▷ B' ≫
          (λ_ (A' ≫ B')).inv =
        (α_ A B IZ).hom ≫
          A ◁ ((ρ_ B).hom ≫ cb.hom ≫ (λ_ B').inv) ≫
          (α_ A IY B').inv ≫
          ((ρ_ A).hom ≫ ca.hom ≫ (λ_ A').inv) ▷ B' ≫
          (α_ IX A' B').hom :=
    nativeCapCompositionFrame A A' B B' ca cb
  simp only [prefixCollapseNat_hom]
  change ((ρ_ V).hom ≫ cc.hom ≫ (λ_ W).inv) ≫ IX ◁ Cg =
    Cf ▷ IZ ≫ (α_ A B IZ).hom ≫
      A ◁ ((ρ_ B).hom ≫ cb.hom ≫ (λ_ B').inv) ≫
      (α_ A IY B').inv ≫
      ((ρ_ A).hom ≫ ca.hom ≫ (λ_ A').inv) ▷ B' ≫
      (α_ IX A' B').hom
  simp only [Category.assoc]
  exact Eq.trans
    (congrArg
      (fun k : W ⟶ IX ≫ (A' ≫ B') => (ρ_ V).hom ≫ cc.hom ≫ k) hL)
    (Eq.trans
      (congrArg (fun k : V ⟶ IX ≫ (A' ≫ B') => (ρ_ V).hom ≫ k) hCPost)
      (Eq.trans
        (Category.assoc (ρ_ V).hom Cf
          (A ◁ cb.hom ≫ ca.hom ▷ B' ≫ (λ_ (A' ≫ B')).inv)).symm
        (Eq.trans
          (congrArg
            (fun k : V ≫ IZ ⟶ A ≫ B =>
              k ≫ A ◁ cb.hom ≫ ca.hom ▷ B' ≫
                (λ_ (A' ≫ B')).inv) hR)
          (Eq.trans
            (Category.assoc (Cf ▷ IZ) (ρ_ (A ≫ B)).hom
              (A ◁ cb.hom ≫ ca.hom ▷ B' ≫ (λ_ (A' ≫ B')).inv))
            (congrArg
              (fun k : (A ≫ B) ≫ IZ ⟶ IX ≫ (A' ≫ B') =>
                Cf ▷ IZ ≫ k) hFrame)))))

end CategoryTheory.Tricategory.Precomposition

namespace CategoryTheory.Tricategory.Precomposition

open Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

universe xD wD vD uD

variable {T : Type uD} [TricategoryData.{xD, wD, vD, uD} T]
  {a b c d : T}

/-- The full comparison between precomposition by a composite and nested precomposition.

The local identity-component transformation retains the genuine inner mapId cap.
Its three laws reuse the private cap proofs; no intermediate data API is exported. -/
def preCompCompEquiv (f : a ⟶ b) (g : b ⟶ c) :
    Bicategory.Equivalence (preComp (f ≫ g) d)
      ((preComp g d).comp (preComp f d)) := by
  let S : (c ⟶ d) ⥤ᵖ Hom₃ T a b c d :=
    (Bicategory.Prod.sectR g (c ⟶ d)).toPseudofunctor.comp
      (Bicategory.Prod.sectR f ((b ⟶ c) × (c ⟶ d))).toPseudofunctor
  let L : (c ⟶ d) ⥤ᵖ (a ⟶ d) := S.comp (compL a b c d)
  let R : (c ⟶ d) ⥤ᵖ (a ⟶ d) := S.comp (compR a b c d)
  let H : L ⟶ preComp (f ≫ g) d :=
    { app := fun h => 𝟙 ((f ≫ g) ≫ h)
      naturality := fun η =>
        ρ_ (L.map η) ≪≫
          (comp' : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d)).map₂Iso
            (Iso.prod
              ((comp' : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c)).mapId (f, g))
              (Iso.refl η)) ≪≫
          (λ_ ((preComp (f ≫ g) d).map η)).symm
      naturality_naturality := by
        intro h h' η θ m
        change
          (prefixLeft f g).map₂ m ▷ 𝟙 ((f ≫ g) ≫ h') ≫
              (prefixCollapseNat f g θ).hom =
            (prefixCollapseNat f g η).hom ≫
              𝟙 ((f ≫ g) ≫ h) ◁ (preComp (f ≫ g) d).map₂ m
        exact prefixCollapseNat_naturality (T := T) (d := d) f g m
      naturality_id := by
        intro h
        change
          (prefixCollapseNat f g (𝟙 h)).hom ≫
              𝟙 ((f ≫ g) ≫ h) ◁ ((preComp (f ≫ g) d).mapId h).hom =
            ((prefixLeft f g).mapId h).hom ▷ 𝟙 ((f ≫ g) ≫ h) ≫
              (λ_ (𝟙 ((f ≫ g) ≫ h))).hom ≫
              (ρ_ (𝟙 ((f ≫ g) ≫ h))).inv
        exact prefixCollapseNat_id (T := T) (d := d) f g h
      naturality_comp := by
        intro h h' h'' η θ
        change
          (prefixCollapseNat f g (η ≫ θ)).hom ≫
              𝟙 ((f ≫ g) ≫ h) ◁ ((preComp (f ≫ g) d).mapComp η θ).hom =
            ((prefixLeft f g).mapComp η θ).hom ▷ 𝟙 ((f ≫ g) ≫ h'') ≫
              (α_ ((prefixLeft f g).map η) ((prefixLeft f g).map θ)
                (𝟙 ((f ≫ g) ≫ h''))).hom ≫
              (prefixLeft f g).map η ◁ (prefixCollapseNat f g θ).hom ≫
              (α_ ((prefixLeft f g).map η) (𝟙 ((f ≫ g) ≫ h'))
                ((preComp (f ≫ g) d).map θ)).inv ≫
              (prefixCollapseNat f g η).hom ▷ (preComp (f ≫ g) d).map θ ≫
              (α_ (𝟙 ((f ≫ g) ≫ h)) ((preComp (f ≫ g) d).map η)
                ((preComp (f ≫ g) d).map θ)).hom
        exact prefixCollapseNat_comp (T := T) (d := d) f g η θ }
  let Ecap : Bicategory.Equivalence L (preComp (f ≫ g) d) :=
    Pseudofunctor.StrongTrans.pointwiseEquivalence H
      (fun h => Bicategory.Equivalence.id ((f ≫ g) ≫ h))
      (fun _ => rfl)
  let Eassoc : Bicategory.Equivalence L R :=
    Pseudofunctor.equivPfWhiskerLeft S
      (TricategoryData.associator (a := a) (b := b) (c := c) (d := d))
  have hR : R = (preComp g d).comp (preComp f d) := by
    let Sg : (c ⟶ d) ⥤ᵖ ((b ⟶ c) × (c ⟶ d)) :=
      (Bicategory.Prod.sectR g (c ⟶ d)).toPseudofunctor
    let Sf : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ Hom₃ T a b c d :=
      (Bicategory.Prod.sectR f ((b ⟶ c) × (c ⟶ d))).toPseudofunctor
    let Cg : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d) := comp'
    let Cs : (b ⟶ d) ⥤ᵖ ((a ⟶ b) × (b ⟶ d)) :=
      (Bicategory.Prod.sectR f (b ⟶ d)).toPseudofunctor
    let V : Hom₃ T a b c d ⥤ᵖ ((a ⟶ b) × (b ⟶ d)) :=
      (Pseudofunctor.id (a ⟶ b)).prodMap Cg
    let C : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d) := comp'
    have hSf : Sf.comp V = Cg.comp Cs := Pseudofunctor.sectR_comp_prodMap f Cg
    change (Sg.comp Sf).comp (V.comp C) = (Sg.comp Cg).comp (Cs.comp C)
    calc
      (Sg.comp Sf).comp (V.comp C) = ((Sg.comp Sf).comp V).comp C :=
        (Pseudofunctor.comp_assoc (Sg.comp Sf) V C).symm
      _ = (Sg.comp (Sf.comp V)).comp C :=
        congrArg (fun K => K.comp C) (Pseudofunctor.comp_assoc Sg Sf V)
      _ = (Sg.comp (Cg.comp Cs)).comp C :=
        congrArg (fun K => (Sg.comp K).comp C) hSf
      _ = ((Sg.comp Cg).comp Cs).comp C :=
        congrArg (fun K => K.comp C) (Pseudofunctor.comp_assoc Sg Cg Cs).symm
      _ = (Sg.comp Cg).comp (Cs.comp C) :=
        Pseudofunctor.comp_assoc (Sg.comp Cg) Cs C
  exact Bicategory.Equivalence.rebase rfl hR.symm (Ecap.symm.trans Eassoc)

/-- Varying the fixed precomposition factor through a specified equivalence gives a full
pseudofunctor equivalence. -/
private def preCompFixedFactorEquiv {r s : a ⟶ b}
    (k : Bicategory.SpecifiedEquivalence r s) :
    Bicategory.Equivalence (preComp r d) (preComp s d) :=
  Bicategory.Prod.sectRMapEquivalence
    (comp' : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d)) k

/-- Native precomposition by an identity one-cell is the original tricategorical left unitor. -/
private def preCompUnitEquiv (x d : T) :
    Bicategory.Equivalence (preComp (𝟙 x) d)
      (Pseudofunctor.id (x ⟶ d)) :=
  TricategoryData.leftUnitor

/-- The full native quasi-inverse of precomposition by a specified internal biequivalence. -/
private def preCompQuasiInverse
    (e : TricategoryStruct.SpecifiedBiequivalence a b) (d : T) :
    Pseudofunctor.QuasiInverse (preComp e.hom d) where
  inverse := preComp e.inv d
  unitEquiv :=
    ((preCompCompEquiv (d := d) e.inv e.hom).symm.trans
      (preCompFixedFactorEquiv (d := d) e.invHom)).trans
      (preCompUnitEquiv b d)
  counitEquiv :=
    ((preCompCompEquiv (d := d) e.hom e.inv).symm.trans
      (preCompFixedFactorEquiv (d := d) e.homInv)).trans
      (preCompUnitEquiv a d)

/-- Precomposition by the forward cell of a specified internal biequivalence is a
pseudofunctor biequivalence. -/
theorem preComp_isBiequivalence
    (e : TricategoryStruct.SpecifiedBiequivalence a b) (d : T) :
    (preComp e.hom d).IsBiequivalence :=
  Pseudofunctor.QuasiInverse.isBiequivalence
    (preCompQuasiInverse e d)

end CategoryTheory.Tricategory.Precomposition
