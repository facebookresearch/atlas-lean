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

public import Mathlib.CategoryTheory.Bicategory.Functor.Oplax

/-!
# Unit-image absorption for prelax and oplax functors

The two results retain arbitrary source caps, target whiskers and the weak
unitor frames. No invertibility or pseudofunctor structure is required.
-/

@[expose] public section

namespace CategoryTheory.OplaxFunctor

open Bicategory

universe wB wC vB vC uB uC

/-- Preserve the actual oplax cap and weak left-unitor frame under a target whisker. -/
theorem mapComp_leftUnitor_cap_whisker
    {B : Type uB} [instB : Bicategory.{wB, vB} B]
    {C : Type uC} [instC : Bicategory.{wC, vC} C]
    (G : B ⥤ᵒᵖᴸ C) {b0 b1 : B} (m : b0 ⟶ b0) (h : b0 ⟶ b1)
    (k : m ⟶ 𝟙 b0) {z : C} (t : G.obj b1 ⟶ z) :
    (G.mapComp m h ▷ t) ≫
        (α_ (G.map m) (G.map h) t).hom ≫
        ((G.map₂ k ≫ G.mapId b0) ▷ (G.map h ≫ t)) ≫
        (λ_ (G.map h ≫ t)).hom =
      G.map₂ ((k ▷ h) ≫ (λ_ h).hom) ▷ t := by
  let n : G.obj b0 ⟶ G.obj b0 := G.map m
  let v : G.obj b0 ⟶ G.obj b1 := G.map h
  let q : G.obj b0 ⟶ G.obj b1 := G.map (m ≫ h)
  let i : G.obj b0 ⟶ G.obj b0 := 𝟙 (G.obj b0)
  let Z : G.obj b0 ⟶ z := v ≫ t
  let c : q ⟶ (n ≫ v) := G.mapComp m h
  let k0 : G.map (𝟙 b0) ⟶ i := G.mapId b0
  let d : n ⟶ i := G.map₂ k ≫ k0
  have hSplit : @Eq (q ⟶ v)
      (c ≫ (d ▷ v) ≫ (λ_ v).hom)
      ((c ≫ (G.map₂ k ▷ v)) ≫ (k0 ▷ v) ≫ (λ_ v).hom) := by
    simp only [d, Bicategory.comp_whiskerRight, Category.assoc]
  have hNat : @Eq (q ⟶ (G.map (𝟙 b0) ≫ v))
      (G.map₂ (k ▷ h) ≫ G.mapComp (𝟙 b0) h)
      (c ≫ (G.map₂ k ▷ v)) :=
    G.mapComp_naturality_left k h
  have hNatContext := congrArg
    (fun beta : q ⟶ (G.map (𝟙 b0) ≫ v) =>
      beta ≫ (k0 ▷ v) ≫ (λ_ v).hom) hNat.symm
  have hUnit : @Eq (G.map (𝟙 b0 ≫ h) ⟶ (i ≫ v))
      (G.mapComp (𝟙 b0) h ≫ (k0 ▷ v))
      (G.map₂ (λ_ h).hom ≫ (λ_ v).inv) :=
    G.mapComp_id_left h
  have hUnitContext := congrArg
    (fun beta : G.map (𝟙 b0 ≫ h) ⟶ (i ≫ v) =>
      G.map₂ (k ▷ h) ≫ beta ≫ (λ_ v).hom) hUnit
  have hUnitReduced : @Eq (q ⟶ v)
      ((G.map₂ (k ▷ h) ≫ G.mapComp (𝟙 b0) h) ≫
        (k0 ▷ v) ≫ (λ_ v).hom)
      (G.map₂ (k ▷ h) ≫ G.map₂ (λ_ h).hom) := by
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hUnitContext
  have hMapComp : @Eq (q ⟶ v)
      (G.map₂ (k ▷ h) ≫ G.map₂ (λ_ h).hom)
      (G.map₂ ((k ▷ h) ≫ (λ_ h).hom)) :=
    (G.map₂_comp (k ▷ h) ((λ_ h).hom)).symm
  have hBase : @Eq (q ⟶ v)
      (c ≫ (d ▷ v) ≫ (λ_ v).hom)
      (G.map₂ ((k ▷ h) ≫ (λ_ h).hom)) :=
    Eq.trans hSplit (Eq.trans hNatContext (Eq.trans hUnitReduced hMapComp))
  have hAssoc := Bicategory.associator_naturality_left d v t
  have hAssocContext := congrArg
    (fun beta : ((n ≫ v) ≫ t) ⟶ (i ≫ Z) => beta ≫ (λ_ Z).hom) hAssoc.symm
  have hWhiskerContext := congrArg
    (fun beta : ((i ≫ v) ≫ t) ⟶ Z => ((d ▷ v) ▷ t) ≫ beta)
    (Bicategory.leftUnitor_whiskerRight v t).symm
  have hFrameFirst : @Eq (((n ≫ v) ≫ t) ⟶ Z)
      ((α_ n v t).hom ≫ (d ▷ Z) ≫ (λ_ Z).hom)
      (((d ▷ v) ▷ t) ≫ (α_ i v t).hom ≫ (λ_ Z).hom) := by
    simpa only [Category.assoc] using hAssocContext
  have hFrameSecond : @Eq (((n ≫ v) ≫ t) ⟶ Z)
      (((d ▷ v) ▷ t) ≫ (α_ i v t).hom ≫ (λ_ Z).hom)
      (((d ▷ v) ▷ t) ≫ ((λ_ v).hom ▷ t)) := by
    simpa only [Category.assoc] using hWhiskerContext
  have hFrame := Eq.trans hFrameFirst hFrameSecond
  have hFrameContext := congrArg
    (fun beta : ((n ≫ v) ≫ t) ⟶ Z => (c ▷ t) ≫ beta) hFrame
  have hExposed : @Eq ((q ≫ t) ⟶ Z)
      ((c ▷ t) ≫ (α_ n v t).hom ≫ (d ▷ Z) ≫ (λ_ Z).hom)
      ((c ≫ (d ▷ v) ≫ (λ_ v).hom) ▷ t) := by
    simpa only [Bicategory.comp_whiskerRight, Category.assoc] using hFrameContext
  have hBaseContext := congrArg (fun beta : q ⟶ v => beta ▷ t) hBase
  exact Eq.trans hExposed hBaseContext

end CategoryTheory.OplaxFunctor

namespace CategoryTheory.PrelaxFunctor

open Bicategory

universe wB wC vB vC uB uC

/-- Absorb the two native unitor image columns under an arbitrary source cap and whisker. -/
theorem tensorUnitImages_absorption
    {B : Type uB} [instB : Bicategory.{wB, vB} B]
    {C : Type uC} [instC : Bicategory.{wC, vC} C]
    (G : PrelaxFunctor B C) {b0 b1 : B} (m : b0 ⟶ b0) (h : b0 ⟶ b1)
    (k : m ⟶ 𝟙 b0) {z : C} (t : G.obj b1 ⟶ z) :
    let Q := m ≫ h
    let S : (Q ≫ 𝟙 b1) ⟶ (𝟙 b0 ≫ h) := (ρ_ Q).hom ≫ k ▷ h
    let r := G.map₂ (ρ_ Q).inv ▷ t ≫ G.map (Q ≫ 𝟙 b1) ◁ (ρ_ t).inv
    let mid := G.map₂ S ▷ (t ≫ 𝟙 z) ≫
      G.map (𝟙 b0 ≫ h) ◁ ((ρ_ t).hom ≫ (λ_ t).inv)
    let l := G.map₂ (λ_ h).hom ▷ (𝟙 (G.obj b1) ≫ t) ≫ G.map h ◁ (λ_ t).hom
    r ≫ mid ≫ l = G.map₂ ((k ▷ h) ≫ (λ_ h).hom) ▷ t := by
  dsimp only
  let Q := m ≫ h
  let S : (Q ≫ 𝟙 b1) ⟶ (𝟙 b0 ≫ h) := (ρ_ Q).hom ≫ k ▷ h
  let A0 := G.map (Q ≫ 𝟙 b1)
  let A1 := G.map (𝟙 b0 ≫ h)
  let A2 := G.map h
  let f0 := G.map₂ (ρ_ Q).inv
  let f1 := G.map₂ S
  let f2 := G.map₂ (λ_ h).hom
  have hExchangeRight : A0 ◁ (ρ_ t).inv ≫ f1 ▷ (t ≫ 𝟙 z) =
      f1 ▷ t ≫ A1 ◁ (ρ_ t).inv := whisker_exchange f1 (ρ_ t).inv
  have hExchangeLeft : A1 ◁ (λ_ t).inv ≫ f2 ▷ (𝟙 (G.obj b1) ≫ t) =
      f2 ▷ t ≫ A2 ◁ (λ_ t).inv := whisker_exchange f2 (λ_ t).inv
  change (f0 ▷ t ≫ A0 ◁ (ρ_ t).inv) ≫
    (f1 ▷ (t ≫ 𝟙 z) ≫ A1 ◁ ((ρ_ t).hom ≫ (λ_ t).inv)) ≫
    (f2 ▷ (𝟙 (G.obj b1) ≫ t) ≫ A2 ◁ (λ_ t).hom) = _
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hExchangeRight]
  rw [Bicategory.whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% hExchangeLeft]
  rw [Bicategory.whiskerLeft_inv_hom, Category.comp_id]
  rw [← Bicategory.comp_whiskerRight, ← Bicategory.comp_whiskerRight]
  change (G.map₂ (ρ_ Q).inv ≫ G.map₂ S ≫ G.map₂ (λ_ h).hom) ▷ t = _
  rw [← G.map₂_comp, ← G.map₂_comp]
  simp only [S, Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.PrelaxFunctor
