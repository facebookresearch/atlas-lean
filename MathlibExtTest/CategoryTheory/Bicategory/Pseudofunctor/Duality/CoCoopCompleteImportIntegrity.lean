/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Duality.Co
import MathlibExt.CategoryTheory.Bicategory.Duality.Coop
import MathlibExt.CategoryTheory.Bicategory.Duality.Coop.Coherence
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Basic
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Bridges
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Co
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Coop
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Coop.Map2Iso
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Product
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Basic
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Co
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Coop
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Coop.Composition
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Hom.Co
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Hom.Coop
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Hom.CoopIso
import MathlibExtTest.CategoryTheory.Bicategory.Duality.CoTests
import MathlibExtTest.CategoryTheory.Bicategory.Duality.CoopTests
import MathlibExtTest.CategoryTheory.Bicategory.Duality.Coop.CoherenceTests

/-!
# Full duality consumers with the actual variance and constraint data

All three original tests are imported whole. The consumers below retain
arbitrary bicategories, independent source/target universes, complete native
pseudofunctors, transformations, modifications and both Iso directions.
Co reverses two-cells; Coop additionally reverses one-cells and composition.
-/

noncomputable section

namespace CategoryTheory.CoCoopCompleteImportIntegrity

open CategoryTheory Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB uC vC wC uD vD wD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

example : Bicategory.{wA, vA} (Co A) := inferInstance
example : Bicategory.{wA, vA} (Coop A) := inferInstance

example (F : A ⥤ᵖ B) : Co A ⥤ᵖ Co B := F.co
example (F : A ⥤ᵖ B) : Coop A ⥤ᵖ Coop B := F.coop

example (F : A ⥤ᵖ B) (a : Co A) :
    (F.co.mapId a).hom = (F.mapId (Co.unob a)).inv := rfl

example (F : A ⥤ᵖ B) (a : Co A) :
    (F.co.mapId a).inv = (F.mapId (Co.unob a)).hom := rfl

example (F : A ⥤ᵖ B) {a b c : Co A} (f : a ⟶ b) (g : b ⟶ c) :
    (F.co.mapComp f g).hom = (F.mapComp (Co.toB f) (Co.toB g)).inv := rfl

example (F : A ⥤ᵖ B) {a b c : Co A} (f : a ⟶ b) (g : b ⟶ c) :
    (F.co.mapComp f g).inv = (F.mapComp (Co.toB f) (Co.toB g)).hom := rfl

example (F : A ⥤ᵖ B) {a b c : Coop A} (f : a ⟶ b) (g : b ⟶ c) :
    (F.coop.mapComp f g).hom = (F.mapComp (Coop.toB g) (Coop.toB f)).inv := rfl

example (F : A ⥤ᵖ B) {a b c : Coop A} (f : a ⟶ b) (g : b ⟶ c) :
    (F.coop.mapComp f g).inv = (F.mapComp (Coop.toB g) (Coop.toB f)).hom := rfl

example (F : A ⥤ᵖ B) {a b : Coop A} {f g : a ⟶ b} (I : f ≅ g) :
    Coop.homIso (F.coop.map₂Iso I) = F.map₂Iso (Coop.homIso I) :=
  F.coop_map₂Iso_homIso I

example (F : A ⥤ᵖ B) {a b c d : A}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂Iso (α_ f g h) = F.assocRHS f g h :=
  F.map₂Iso_associator f g h

example (F : A ⥤ᵖ B) {a b c d : A}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂ (α_ f g h).inv =
      ((((F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom) ≫
        (α_ (F.map f) (F.map g) (F.map h)).inv) ≫
          (F.mapComp f g).inv ▷ F.map h) ≫ (F.mapComp (f ≫ g) h).inv :=
  Pseudofunctor.Dual.assoc_inv_lb F f g h

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) : (F.comp G).co = F.co.comp G.co :=
  Pseudofunctor.co_comp F G

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) : (F.comp G).coop = F.coop.comp G.coop :=
  Pseudofunctor.coop_comp F G

example (F : A ⥤ᵖ B) (G : C ⥤ᵖ D) :
    (Pseudofunctor.prodMap F G).co = Pseudofunctor.prodMap F.co G.co :=
  Pseudofunctor.co_prodMap F G

example (F : A ⥤ᵖ B) (G : C ⥤ᵖ D) :
    (Pseudofunctor.prodMap F G).coop = Pseudofunctor.prodMap F.coop G.coop :=
  Pseudofunctor.coop_prodMap F G

example {X Y : Type uA} [Bicategory.{wA, vA} X] [Bicategory.{wA, vA} Y] :
    (inferInstance : Bicategory (Co X × Co Y)) =
      (inferInstance : Bicategory (Co (X × Y))) := co_prod

example {X Y : Type uA} [Bicategory.{wA, vA} X] [Bicategory.{wA, vA} Y] :
    (inferInstance : Bicategory (Coop X × Coop Y)) =
      (inferInstance : Bicategory (Coop (X × Y))) := coop_prod

example (F : PrelaxFunctor A B) {a b : A} {f f1 g g1 : a ⟶ b}
    (hf : f = f1) (hg : g = g1) {I : f ≅ g} {J : f1 ≅ g1}
    (hI : HEq I J) : HEq (F.map₂Iso I) (F.map₂Iso J) :=
  F.map₂Iso_heq hf hg hI

section Transformations

variable {F G H : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ H)

example (a : A) :
    η.app a ◁ (G.mapId a).inv ≫ (η.naturality (𝟙 a)).inv =
      ((ρ_ (η.app a)).hom ≫ (λ_ (η.app a)).inv) ≫ (F.mapId a).inv ▷ η.app a :=
  Pseudofunctor.StrongTrans.naturality_id_inv_lb η a

example : F.co ⟶ G.co := Pseudofunctor.StrongTrans.co η
example : G.coop ⟶ F.coop := Pseudofunctor.StrongTrans.coop η

example {a b : Co A} (f : a ⟶ b) :
    ((Pseudofunctor.StrongTrans.co η).naturality f).hom =
      (η.naturality (Co.toB f)).inv := rfl

example {a b : Coop A} (f : a ⟶ b) :
    ((Pseudofunctor.StrongTrans.coop η).naturality f).inv =
      (η.naturality (Coop.toB f)).inv := rfl

example : Pseudofunctor.StrongTrans.co (η ≫ θ) =
    Pseudofunctor.StrongTrans.co η ≫ Pseudofunctor.StrongTrans.co θ :=
  Pseudofunctor.StrongTrans.co_comp η θ

example : Pseudofunctor.StrongTrans.coop (η ≫ θ) =
    Pseudofunctor.StrongTrans.coop θ ≫ Pseudofunctor.StrongTrans.coop η :=
  Pseudofunctor.StrongTrans.coop_comp η θ

end Transformations

section Modifications

variable {F G : A ⥤ᵖ B} {η θ ι : F ⟶ G}

example (Γ : η ⟶ θ) :
    Pseudofunctor.StrongTrans.co θ ⟶ Pseudofunctor.StrongTrans.co η :=
  Pseudofunctor.StrongTrans.Hom.co Γ

example (Γ : η ⟶ θ) :
    Pseudofunctor.StrongTrans.coop θ ⟶ Pseudofunctor.StrongTrans.coop η :=
  Pseudofunctor.StrongTrans.Hom.coop Γ

example (Γ : η ⟶ θ) (Δ : θ ⟶ ι) :
    Pseudofunctor.StrongTrans.Hom.co (Γ ≫ Δ) =
      Pseudofunctor.StrongTrans.Hom.co Δ ≫ Pseudofunctor.StrongTrans.Hom.co Γ :=
  Pseudofunctor.StrongTrans.Hom.co_comp Γ Δ

example (Γ : η ⟶ θ) (Δ : θ ⟶ ι) :
    Pseudofunctor.StrongTrans.Hom.coop (Γ ≫ Δ) =
      Pseudofunctor.StrongTrans.Hom.coop Δ ≫ Pseudofunctor.StrongTrans.Hom.coop Γ :=
  Pseudofunctor.StrongTrans.Hom.coop_comp Γ Δ

example (Y : η ≅ θ) :
    Pseudofunctor.StrongTrans.coop θ ≅ Pseudofunctor.StrongTrans.coop η :=
  Pseudofunctor.StrongTrans.coopIso Y

example (Y : η ≅ θ) :
    (Pseudofunctor.StrongTrans.coopIso Y).hom = Pseudofunctor.StrongTrans.Hom.coop Y.hom := rfl

example (Y : η ≅ θ) :
    (Pseudofunctor.StrongTrans.coopIso Y).inv = Pseudofunctor.StrongTrans.Hom.coop Y.inv := rfl

end Modifications

example {a b : Coop A} {f g h i : a ⟶ b}
    [BicategoricalCoherence g h] (e : f ≅ g) (k : h ≅ i) :
    Coop.homIso (e ≪⊗≫ k) =
      Coop.homIso k ≪≫ Coop.homIso (⊗𝟙 : g ≅ h) ≪≫ Coop.homIso e :=
  Coop.homIso_bicategoricalIsoComp e k

end CategoryTheory.CoCoopCompleteImportIntegrity

end
