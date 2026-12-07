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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.Unit
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.InverseNaturality

/-!
# Left-unit naturality for pseudofunctors

Neutral bicategorical pasting supplies the complete modification Iso and its
mapped-identity component. The inverse square uses the actual chosen
composition-unit equivalences and the generic inverse-naturality construction.
These declarations assume no Bicat Data law and do not construct an outer
inverse StrongTrans or its component formula.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w v u w₁ w₂ v₁ v₂ u₁ u₂

namespace Bicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- Identify the factorized left-unit word without discarding its identity cap. -/
theorem leftUnitNaturality_cap_factorization {a b : C} {m : a ⟶ a}
    (k : m ⟶ 𝟙 a) (q : a ⟶ b) :
    ((k ▷ q) ▷ 𝟙 b) ≫ ((λ_ q).hom ▷ 𝟙 b) ≫
        (ρ_ q).hom ≫ (λ_ q).inv =
      (α_ m q (𝟙 b)).hom ≫ m ◁ (ρ_ q).hom ≫ (k ▷ q) := by
  calc
    _ = ((k ▷ q) ▷ 𝟙 b) ≫ (ρ_ (𝟙 a ≫ q)).hom := by
      have h := congrArg
        (fun z => ((k ▷ q) ▷ 𝟙 b) ≫ z ≫ (λ_ q).inv)
        (rightUnitor_naturality (λ_ q).hom)
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
    _ = (ρ_ (m ≫ q)).hom ≫ (k ▷ q) :=
      rightUnitor_naturality (k ▷ q)
    _ = (α_ m q (𝟙 b)).hom ≫ m ◁ (ρ_ q).hom ≫ (k ▷ q) := by
      simpa only [Category.assoc] using
        congrArg (fun z => z ≫ (k ▷ q)) (rightUnitor_comp m q)

end Bicategory

namespace Pseudofunctor

open scoped Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
variable {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- Full left-unit naturality, with the original composition-unit transformations. -/
def leftUnitNaturalityIso {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (hcomp (𝟙 (Pseudofunctor.id A)) η ≫ compIdCompHom G) ≅
      (compIdCompHom F ≫ η) := by
  let I : A ⥤ᵖ A := Pseudofunctor.id A
  let H : (I.comp F) ⟶ (I.comp G) := pfWhiskerLeft I η
  have hH : HEq H η :=
    StrongTrans.st_hext (id_comp' F) (id_comp' G) HEq.rfl HEq.rfl
  let core : hcomp (𝟙 I) η ≅ H :=
    whiskerRightIso (pfWhiskerRightOne I F) H ≪≫ λ_ H
  exact Bicategory.transportIsoOfHEq (id_comp' F) (id_comp' G)
    (compIdCompHom_eqToHom F) (compIdCompHom_eqToHom G) core hH

/-- The full inverse square retains the actual chosen composition-unit equivalences. -/
def leftUnitInverseNaturalityIso {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (η ≫ compIdCompInv G) ≅
      (compIdCompInv F ≫ hcomp (𝟙 (Pseudofunctor.id A)) η) :=
  Bicategory.SpecifiedEquivalence.inverseNaturalityIso
    (compIdCompEquiv F).toSpecified (compIdCompEquiv G).toSpecified
    (hcomp (𝟙 (Pseudofunctor.id A)) η) η (leftUnitNaturalityIso η)

/-- The complete Iso retains the native mapped-identity cap in its component word. -/
theorem leftUnitNaturalityIso_hom_app {F G : A ⥤ᵖ B} (η : F ⟶ G) (a : A) :
    (leftUnitNaturalityIso η).hom.as.app a =
      (((F.mapId a).hom ▷ η.app a) ▷ 𝟙 (G.obj a)) ≫
        ((λ_ (η.app a)).hom ▷ 𝟙 (G.obj a)) ≫
        (ρ_ (η.app a)).hom ≫ (λ_ (η.app a)).inv := by
  let I : A ⥤ᵖ A := Pseudofunctor.id A
  let H : (I.comp F) ⟶ (I.comp G) := pfWhiskerLeft I η
  let core : hcomp (𝟙 I) η ≅ H :=
    whiskerRightIso (pfWhiskerRightOne I F) H ≪≫ λ_ H
  have hH : HEq H η :=
    StrongTrans.st_hext (id_comp' F) (id_comp' G) HEq.rfl HEq.rfl
  have h := StrongTrans.Hom.transportIsoOfHEq_hom_app_heq
    (id_comp' F) (id_comp' G) (compIdCompHom_eqToHom F)
    (compIdCompHom_eqToHom G) core hH a
  have hCore : HEq (core.hom.as.app a)
      (((F.mapId a).hom ▷ η.app a) ≫ (λ_ (η.app a)).hom) := by
    dsimp [core, H, I]
    exact HEq.rfl
  have hPrefix : HEq ((ρ_ ((hcomp (𝟙 I) η).app a)).hom)
      ((ρ_ (F.map (𝟙 a) ≫ η.app a)).hom) := by
    exact HEq.rfl
  have hSuffix : HEq ((λ_ (H.app a)).inv) ((λ_ (η.app a)).inv) := by
    exact HEq.rfl
  have hTail := CategoryTheory.heq_comp
    (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) hCore hSuffix
  have hWord := CategoryTheory.heq_comp
    (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) hPrefix hTail
  apply eq_of_heq
  exact h.trans (hWord.trans (heq_of_eq (by bicategory)))

/-- The full Iso has the intended original Data component. -/
theorem leftUnitNaturalityIso_hom_app_data {F G : A ⥤ᵖ B} (η : F ⟶ G) (a : A) :
    (leftUnitNaturalityIso η).hom.as.app a =
      (α_ (F.map (𝟙 a)) (η.app a) (𝟙 (G.obj a))).hom ≫
        F.map (𝟙 a) ◁ (ρ_ (η.app a)).hom ≫ (F.mapId a).hom ▷ η.app a := by
  rw [leftUnitNaturalityIso_hom_app]
  exact Bicategory.leftUnitNaturality_cap_factorization (F.mapId a).hom (η.app a)

/-- Normalize the literal diagonal compositor, including its mapped section cap. -/
theorem left_unit_compositor_normalization {F G : A ⥤ᵖ B}
    (u : F ⟶ G) (a : A) {r : B} (y : G.obj a ⟶ r) :
    (F.map₂ (ρ_ (𝟙 a)).inv ▷ (u.app a ≫ y)) ≫
        ((F.mapComp (𝟙 a) (𝟙 a)).hom ▷ (u.app a ≫ y)) ≫
        (α_ (F.map (𝟙 a)) (F.map (𝟙 a)) (u.app a ≫ y)).hom ≫
        F.map (𝟙 a) ◁ (α_ (F.map (𝟙 a)) (u.app a) y).inv ≫
        F.map (𝟙 a) ◁ ((u.naturality (𝟙 a)).hom ▷ y) ≫
        (α_ (F.map (𝟙 a)) (u.app a ≫ G.map (𝟙 a)) y).inv ≫
        ((α_ (F.map (𝟙 a)) (u.app a) (G.map (𝟙 a))).inv ▷ y) ≫
        (α_ (F.map (𝟙 a) ≫ u.app a) (G.map (𝟙 a)) y).hom =
      (α_ (F.map (𝟙 a)) (u.app a) y).inv ≫
        (F.map (𝟙 a) ≫ u.app a) ◁ ((λ_ y).inv ≫ ((G.mapId a).inv ▷ y)) := by
  let i : a ⟶ a := 𝟙 a
  let m : F.obj a ⟶ F.obj a := F.map i
  let n : G.obj a ⟶ G.obj a := G.map i
  let x : F.obj a ⟶ G.obj a := u.app a
  let z : F.obj a ⟶ r := x ≫ y
  let k : m ≅ 𝟙 (F.obj a) := F.mapId a
  let l : n ≅ 𝟙 (G.obj a) := G.mapId a
  let t : y ⟶ n ≫ y := (λ_ y).inv ≫ (l.inv ▷ y)
  change (F.map₂ (ρ_ i).inv ▷ z) ≫ ((F.mapComp i i).hom ▷ z) ≫
      (α_ m m z).hom ≫ m ◁ (α_ m x y).inv ≫
      m ◁ ((u.naturality i).hom ▷ y) ≫ (α_ m (x ≫ n) y).inv ≫
      ((α_ m x n).inv ▷ y) ≫ (α_ (m ≫ x) n y).hom =
    (α_ m x y).inv ≫ (m ≫ x) ◁ t
  -- The native mapId inverse formula already identifies the initial cap word.
  have hCap : F.map₂ (ρ_ i).inv ≫ (F.mapComp i i).hom =
      (ρ_ m).inv ≫ m ◁ k.inv := by
    have h := congrArg
      (fun β : m ≫ 𝟙 (F.obj a) ⟶ m ≫ m => (ρ_ m).inv ≫ β)
      (F.whiskerLeft_mapId_inv i)
    change (ρ_ m).inv ≫ m ◁ k.inv =
      (ρ_ m).inv ≫ (ρ_ m).hom ≫ F.map₂ (ρ_ i).inv ≫
        (F.mapComp i i).hom at h
    simpa only [Iso.inv_hom_id_assoc] using h.symm
  have hNat : (u.naturality i).hom =
      (k.hom ▷ x) ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ l.inv :=
    StrongTrans.naturality_id_hom u a
  -- Pre- and postcompose the actual pentagon, then cancel its Iso factors.
  have hTail : (α_ m (x ≫ n) y).inv ≫ ((α_ m x n).inv ▷ y) ≫
      (α_ (m ≫ x) n y).hom =
    m ◁ (α_ x n y).hom ≫ (α_ m x (n ≫ y)).inv := by
    have h := congrArg
      (fun β : ((m ≫ x) ≫ n) ≫ y ⟶ m ≫ (x ≫ (n ≫ y)) =>
        (α_ m (x ≫ n) y).inv ≫ ((α_ m x n).inv ▷ y) ≫ β ≫
          (α_ m x (n ≫ y)).inv)
      (pentagon m x n y)
    simpa only [Category.assoc, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h.symm
  have hK : (α_ m x y).inv ≫ ((k.hom ▷ x) ▷ y) =
      (k.hom ▷ z) ≫ (α_ (𝟙 (F.obj a)) x y).inv :=
    (associator_inv_naturality_left k.hom x y).symm
  have hLambda : (α_ (𝟙 (F.obj a)) x y).inv ≫ ((λ_ x).hom ▷ y) =
      (λ_ z).hom := by
    have h := congrArg
      (fun β : (𝟙 (F.obj a) ≫ x) ≫ y ⟶ x ≫ y =>
        (α_ (𝟙 (F.obj a)) x y).inv ≫ β)
      (leftUnitor_whiskerRight x y)
    simpa only [Iso.inv_hom_id_assoc] using h
  have hPre : ((α_ m x y).inv ≫ ((k.hom ▷ x) ▷ y)) ≫
      ((λ_ x).hom ▷ y) = (k.hom ▷ z) ≫ (λ_ z).hom := by
    calc
      _ = ((k.hom ▷ z) ≫ (α_ (𝟙 (F.obj a)) x y).inv) ≫
          ((λ_ x).hom ▷ y) :=
        congrArg (fun β => β ≫ ((λ_ x).hom ▷ y)) hK
      _ = (k.hom ▷ z) ≫
          ((α_ (𝟙 (F.obj a)) x y).inv ≫ ((λ_ x).hom ▷ y)) :=
        Category.assoc _ _ _
      _ = (k.hom ▷ z) ≫ (λ_ z).hom :=
        congrArg (fun β => (k.hom ▷ z) ≫ β) hLambda
  have hMoveL : ((x ◁ l.inv) ▷ y) ≫ (α_ x n y).hom =
      (α_ x (𝟙 (G.obj a)) y).hom ≫ x ◁ (l.inv ▷ y) :=
    associator_naturality_middle x l.inv y
  have hPost : ((ρ_ x).inv ▷ y) ≫
      (((x ◁ l.inv) ▷ y) ≫ (α_ x n y).hom) = x ◁ t := by
    calc
      _ = ((ρ_ x).inv ▷ y) ≫
          ((α_ x (𝟙 (G.obj a)) y).hom ≫ x ◁ (l.inv ▷ y)) :=
        congrArg (fun β => ((ρ_ x).inv ▷ y) ≫ β) hMoveL
      _ = (((ρ_ x).inv ▷ y) ≫ (α_ x (𝟙 (G.obj a)) y).hom) ≫
          x ◁ (l.inv ▷ y) :=
        (Category.assoc _ _ _).symm
      _ = (x ◁ (λ_ y).inv) ≫ x ◁ (l.inv ▷ y) :=
        congrArg (fun β => β ≫ x ◁ (l.inv ▷ y))
          (triangle_assoc_comp_right_inv x y)
      _ = x ◁ t :=
        (whiskerLeft_comp x (λ_ y).inv (l.inv ▷ y)).symm
  -- The actual identity naturality removes the inner source cap, not by assumption.
  have hInner : (α_ m x y).inv ≫ ((u.naturality i).hom ▷ y) ≫
      (α_ x n y).hom = (k.hom ▷ z) ≫ (λ_ z).hom ≫ x ◁ t := by
    calc
      _ = (α_ m x y).inv ≫
          (((k.hom ▷ x) ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ l.inv) ▷ y) ≫
          (α_ x n y).hom :=
        congrArg
          (fun β : m ≫ x ⟶ x ≫ n =>
            (α_ m x y).inv ≫ (β ▷ y) ≫ (α_ x n y).hom) hNat
      _ = (((α_ m x y).inv ≫ ((k.hom ▷ x) ▷ y)) ≫ ((λ_ x).hom ▷ y)) ≫
          (((ρ_ x).inv ▷ y) ≫ (((x ◁ l.inv) ▷ y) ≫ (α_ x n y).hom)) := by
        simp only [comp_whiskerRight, Category.assoc]
      _ = ((k.hom ▷ z) ≫ (λ_ z).hom) ≫
          (((ρ_ x).inv ▷ y) ≫ (((x ◁ l.inv) ▷ y) ≫ (α_ x n y).hom)) :=
        congrArg
          (fun β => β ≫
            (((ρ_ x).inv ▷ y) ≫ (((x ◁ l.inv) ▷ y) ≫ (α_ x n y).hom))) hPre
      _ = ((k.hom ▷ z) ≫ (λ_ z).hom) ≫ x ◁ t :=
        congrArg (fun β => ((k.hom ▷ z) ≫ (λ_ z).hom) ≫ β) hPost
      _ = (k.hom ▷ z) ≫ (λ_ z).hom ≫ x ◁ t :=
        Category.assoc _ _ _
  have hMoveK : ((m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom =
      (α_ m (𝟙 (F.obj a)) z).hom ≫ m ◁ (k.inv ▷ z) :=
    associator_naturality_middle m k.inv z
  have hKCancel : (((m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom) ≫
      m ◁ (k.hom ▷ z) = (α_ m (𝟙 (F.obj a)) z).hom := by
    calc
      _ = ((α_ m (𝟙 (F.obj a)) z).hom ≫ m ◁ (k.inv ▷ z)) ≫
          m ◁ (k.hom ▷ z) :=
        congrArg (fun β => β ≫ m ◁ (k.hom ▷ z)) hMoveK
      _ = (α_ m (𝟙 (F.obj a)) z).hom ≫
          (m ◁ (k.inv ▷ z) ≫ m ◁ (k.hom ▷ z)) :=
        Category.assoc _ _ _
      _ = (α_ m (𝟙 (F.obj a)) z).hom ≫ 𝟙 (m ≫ (𝟙 (F.obj a) ≫ z)) :=
        congrArg (fun β => (α_ m (𝟙 (F.obj a)) z).hom ≫ β)
          (whiskerLeft_inv_hom m (whiskerRightIso k z))
      _ = (α_ m (𝟙 (F.obj a)) z).hom :=
        Category.comp_id _
  have hCancel : (((ρ_ m).inv ≫ m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom ≫
      m ◁ ((k.hom ▷ z) ≫ (λ_ z).hom ≫ x ◁ t) = m ◁ (x ◁ t) := by
    calc
      _ = ((ρ_ m).inv ▷ z) ≫
          ((((m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom) ≫ m ◁ (k.hom ▷ z)) ≫
          m ◁ (λ_ z).hom ≫ m ◁ (x ◁ t) := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      _ = ((ρ_ m).inv ▷ z) ≫ (α_ m (𝟙 (F.obj a)) z).hom ≫
          m ◁ (λ_ z).hom ≫ m ◁ (x ◁ t) :=
        congrArg
          (fun β => ((ρ_ m).inv ▷ z) ≫ β ≫ m ◁ (λ_ z).hom ≫ m ◁ (x ◁ t))
          hKCancel
      _ = (((ρ_ m).inv ▷ z) ≫ (α_ m (𝟙 (F.obj a)) z).hom) ≫
          (m ◁ (λ_ z).hom ≫ m ◁ (x ◁ t)) :=
        (Category.assoc _ _ _).symm
      _ = (m ◁ (λ_ z).inv) ≫ (m ◁ (λ_ z).hom ≫ m ◁ (x ◁ t)) :=
        congrArg (fun β => β ≫ (m ◁ (λ_ z).hom ≫ m ◁ (x ◁ t)))
          (triangle_assoc_comp_right_inv m z)
      _ = (m ◁ (λ_ z).inv ≫ m ◁ (λ_ z).hom) ≫ m ◁ (x ◁ t) :=
        (Category.assoc _ _ _).symm
      _ = 𝟙 (m ≫ z) ≫ m ◁ (x ◁ t) :=
        congrArg (fun β => β ≫ m ◁ (x ◁ t)) (whiskerLeft_inv_hom m (λ_ z))
      _ = m ◁ (x ◁ t) :=
        Category.id_comp _
  calc
    _ = ((F.map₂ (ρ_ i).inv ≫ (F.mapComp i i).hom) ▷ z) ≫
        (α_ m m z).hom ≫ m ◁ (α_ m x y).inv ≫
        m ◁ ((u.naturality i).hom ▷ y) ≫ (α_ m (x ≫ n) y).inv ≫
        ((α_ m x n).inv ▷ y) ≫ (α_ (m ≫ x) n y).hom := by
      simp only [comp_whiskerRight, Category.assoc]
    _ = (((ρ_ m).inv ≫ m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom ≫
        m ◁ (α_ m x y).inv ≫ m ◁ ((u.naturality i).hom ▷ y) ≫
        (α_ m (x ≫ n) y).inv ≫ ((α_ m x n).inv ▷ y) ≫
        (α_ (m ≫ x) n y).hom :=
      congrArg
        (fun β : m ⟶ m ≫ m => (β ▷ z) ≫ (α_ m m z).hom ≫
          m ◁ (α_ m x y).inv ≫ m ◁ ((u.naturality i).hom ▷ y) ≫
          (α_ m (x ≫ n) y).inv ≫ ((α_ m x n).inv ▷ y) ≫
          (α_ (m ≫ x) n y).hom) hCap
    _ = (((ρ_ m).inv ≫ m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom ≫
        m ◁ (α_ m x y).inv ≫ m ◁ ((u.naturality i).hom ▷ y) ≫
        (m ◁ (α_ x n y).hom ≫ (α_ m x (n ≫ y)).inv) :=
      congrArg
        (fun β : m ≫ ((x ≫ n) ≫ y) ⟶ (m ≫ x) ≫ (n ≫ y) =>
          (((ρ_ m).inv ≫ m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom ≫
          m ◁ (α_ m x y).inv ≫ m ◁ ((u.naturality i).hom ▷ y) ≫ β) hTail
    _ = (((ρ_ m).inv ≫ m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom ≫
        m ◁ ((α_ m x y).inv ≫ ((u.naturality i).hom ▷ y) ≫
          (α_ x n y).hom) ≫ (α_ m x (n ≫ y)).inv := by
      simp only [whiskerLeft_comp, Category.assoc]
    _ = (((ρ_ m).inv ≫ m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom ≫
        m ◁ ((k.hom ▷ z) ≫ (λ_ z).hom ≫ x ◁ t) ≫
        (α_ m x (n ≫ y)).inv :=
      congrArg
        (fun β : m ≫ z ⟶ x ≫ (n ≫ y) =>
          (((ρ_ m).inv ≫ m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom ≫
          m ◁ β ≫ (α_ m x (n ≫ y)).inv) hInner
    _ = ((((ρ_ m).inv ≫ m ◁ k.inv) ▷ z) ≫ (α_ m m z).hom ≫
        m ◁ ((k.hom ▷ z) ≫ (λ_ z).hom ≫ x ◁ t)) ≫
        (α_ m x (n ≫ y)).inv := by
      simp only [Category.assoc]
    _ = m ◁ (x ◁ t) ≫ (α_ m x (n ≫ y)).inv :=
      congrArg (fun β => β ≫ (α_ m x (n ≫ y)).inv) hCancel
    _ = (α_ m x y).inv ≫ (m ≫ x) ◁ t :=
      associator_inv_naturality_right m x t

end Pseudofunctor

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The normalized compositor satisfies the forward left-unit composition word. -/
theorem left_unit_outer_composition_word {p q r : B} {m : p ⟶ p} {n : q ⟶ q}
    (k : m ⟶ 𝟙 p) (l : n ≅ 𝟙 q) (x : p ⟶ q) (y : q ⟶ r) :
    (((α_ m x y).inv ≫ (m ≫ x) ◁ ((λ_ y).inv ≫ (l.inv ▷ y))) ▷ 𝟙 r) ≫
        (α_ (m ≫ x) (n ≫ y) (𝟙 r)).hom ≫
        (m ≫ x) ◁ ((ρ_ (n ≫ y)).hom ≫ (l.hom ▷ y)) ≫
        (α_ (m ≫ x) (𝟙 q) y).inv ≫
        (((ρ_ (m ≫ x)).hom ≫ (k ▷ x)) ▷ y) ≫
        (α_ (𝟙 p) x y).hom =
      (ρ_ (m ≫ (x ≫ y))).hom ≫ (k ▷ (x ≫ y)) := by
  let M : p ⟶ q := m ≫ x
  let N : q ⟶ r := n ≫ y
  let z : p ⟶ r := x ≫ y
  let t : y ⟶ N := (λ_ y).inv ≫ (l.inv ▷ y)
  let d : m ≫ z ⟶ M ≫ N := (α_ m x y).inv ≫ M ◁ t
  change (d ▷ 𝟙 r) ≫ (α_ M N (𝟙 r)).hom ≫
      M ◁ ((ρ_ N).hom ≫ (l.hom ▷ y)) ≫ (α_ M (𝟙 q) y).inv ≫
      (((ρ_ M).hom ≫ (k ▷ x)) ▷ y) ≫ (α_ (𝟙 p) x y).hom =
    (ρ_ (m ≫ z)).hom ≫ (k ▷ z)
  -- Fold the first unitor word, then use naturality at the actual compositor d.
  have hR : (d ▷ 𝟙 r) ≫ (α_ M N (𝟙 r)).hom ≫
      M ◁ ((ρ_ N).hom ≫ (l.hom ▷ y)) =
    (ρ_ (m ≫ z)).hom ≫ d ≫ M ◁ (l.hom ▷ y) := by
    calc
      _ = (d ▷ 𝟙 r) ≫ ((α_ M N (𝟙 r)).hom ≫ M ◁ (ρ_ N).hom) ≫
          M ◁ (l.hom ▷ y) := by
        simp only [whiskerLeft_comp, Category.assoc]
      _ = (d ▷ 𝟙 r) ≫ (ρ_ (M ≫ N)).hom ≫ M ◁ (l.hom ▷ y) :=
        congrArg (fun β => (d ▷ 𝟙 r) ≫ β ≫ M ◁ (l.hom ▷ y))
          (rightUnitor_comp M N).symm
      _ = ((d ▷ 𝟙 r) ≫ (ρ_ (M ≫ N)).hom) ≫ M ◁ (l.hom ▷ y) :=
        (Category.assoc _ _ _).symm
      _ = ((ρ_ (m ≫ z)).hom ≫ d) ≫ M ◁ (l.hom ▷ y) :=
        congrArg (fun β => β ≫ M ◁ (l.hom ▷ y)) (rightUnitor_naturality d)
      _ = (ρ_ (m ≫ z)).hom ≫ d ≫ M ◁ (l.hom ▷ y) :=
        Category.assoc _ _ _
  have hCap : d ≫ M ◁ (l.hom ▷ y) =
      (α_ m x y).inv ≫ M ◁ (λ_ y).inv := by
    calc
      _ = ((α_ m x y).inv ≫ M ◁ (λ_ y).inv) ≫
          (M ◁ (l.inv ▷ y) ≫ M ◁ (l.hom ▷ y)) := by
        dsimp only [d, t]
        simp only [whiskerLeft_comp, Category.assoc]
      _ = ((α_ m x y).inv ≫ M ◁ (λ_ y).inv) ≫
          𝟙 (M ≫ (𝟙 q ≫ y)) :=
        congrArg (fun β => ((α_ m x y).inv ≫ M ◁ (λ_ y).inv) ≫ β)
          (whiskerLeft_inv_hom M (whiskerRightIso l y))
      _ = (α_ m x y).inv ≫ M ◁ (λ_ y).inv :=
        Category.comp_id _
  have hTriangle : M ◁ (λ_ y).inv ≫ (α_ M (𝟙 q) y).inv ≫
      ((ρ_ M).hom ▷ y) = 𝟙 (M ≫ y) := by
    calc
      _ = M ◁ (λ_ y).inv ≫ M ◁ (λ_ y).hom :=
        congrArg (fun β => M ◁ (λ_ y).inv ≫ β) (triangle_assoc_comp_right M y)
      _ = 𝟙 (M ≫ y) :=
        whiskerLeft_inv_hom M (λ_ y)
  have hK : ((k ▷ x) ▷ y) ≫ (α_ (𝟙 p) x y).hom =
      (α_ m x y).hom ≫ (k ▷ z) :=
    associator_naturality_left k x y
  calc
    _ = ((d ▷ 𝟙 r) ≫ (α_ M N (𝟙 r)).hom ≫
        M ◁ ((ρ_ N).hom ≫ (l.hom ▷ y))) ≫ (α_ M (𝟙 q) y).inv ≫
        (((ρ_ M).hom ≫ (k ▷ x)) ▷ y) ≫ (α_ (𝟙 p) x y).hom := by
      simp only [Category.assoc]
    _ = ((ρ_ (m ≫ z)).hom ≫ d ≫ M ◁ (l.hom ▷ y)) ≫
        (α_ M (𝟙 q) y).inv ≫ (((ρ_ M).hom ≫ (k ▷ x)) ▷ y) ≫
        (α_ (𝟙 p) x y).hom :=
      congrArg
        (fun β => β ≫ (α_ M (𝟙 q) y).inv ≫
          (((ρ_ M).hom ≫ (k ▷ x)) ▷ y) ≫ (α_ (𝟙 p) x y).hom) hR
    _ = ((ρ_ (m ≫ z)).hom ≫ (d ≫ M ◁ (l.hom ▷ y))) ≫
        (α_ M (𝟙 q) y).inv ≫ (((ρ_ M).hom ≫ (k ▷ x)) ▷ y) ≫
        (α_ (𝟙 p) x y).hom := by
      simp only [Category.assoc]
    _ = ((ρ_ (m ≫ z)).hom ≫ ((α_ m x y).inv ≫ M ◁ (λ_ y).inv)) ≫
        (α_ M (𝟙 q) y).inv ≫ (((ρ_ M).hom ≫ (k ▷ x)) ▷ y) ≫
        (α_ (𝟙 p) x y).hom :=
      congrArg
        (fun β => ((ρ_ (m ≫ z)).hom ≫ β) ≫ (α_ M (𝟙 q) y).inv ≫
          (((ρ_ M).hom ≫ (k ▷ x)) ▷ y) ≫ (α_ (𝟙 p) x y).hom) hCap
    _ = ((ρ_ (m ≫ z)).hom ≫ (α_ m x y).inv) ≫
        (M ◁ (λ_ y).inv ≫ (α_ M (𝟙 q) y).inv ≫ ((ρ_ M).hom ▷ y)) ≫
        ((k ▷ x) ▷ y) ≫ (α_ (𝟙 p) x y).hom := by
      simp only [comp_whiskerRight, Category.assoc]
    _ = ((ρ_ (m ≫ z)).hom ≫ (α_ m x y).inv) ≫ 𝟙 (M ≫ y) ≫
        ((k ▷ x) ▷ y) ≫ (α_ (𝟙 p) x y).hom :=
      congrArg
        (fun β => ((ρ_ (m ≫ z)).hom ≫ (α_ m x y).inv) ≫ β ≫
          ((k ▷ x) ▷ y) ≫ (α_ (𝟙 p) x y).hom) hTriangle
    _ = (ρ_ (m ≫ z)).hom ≫
        ((α_ m x y).inv ≫ (((k ▷ x) ▷ y) ≫ (α_ (𝟙 p) x y).hom)) := by
      dsimp only [M]
      let b : (m ≫ z) ≫ 𝟙 r ⟶ (m ≫ x) ≫ y :=
        (ρ_ (m ≫ z)).hom ≫ (α_ m x y).inv
      have hb : b ≫ 𝟙 ((m ≫ x) ≫ y) = b := Category.comp_id b
      have h := congrArg
        (fun β : (m ≫ z) ≫ 𝟙 r ⟶ (m ≫ x) ≫ y =>
          β ≫ ((k ▷ x) ▷ y) ≫ (α_ (𝟙 p) x y).hom) hb
      simpa only [b, Category.assoc] using h
    _ = (ρ_ (m ≫ z)).hom ≫ ((α_ m x y).inv ≫ ((α_ m x y).hom ≫ (k ▷ z))) :=
      congrArg (fun β => (ρ_ (m ≫ z)).hom ≫ (α_ m x y).inv ≫ β) hK
    _ = (ρ_ (m ≫ z)).hom ≫ (k ▷ z) := by
      simp only [Iso.inv_hom_id_assoc]

end Bicategory

end CategoryTheory
