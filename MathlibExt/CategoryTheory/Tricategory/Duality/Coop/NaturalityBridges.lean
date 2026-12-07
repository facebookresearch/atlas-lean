/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.Naturality

/-!
# `T^{coop}` naturality bridges

This module provides the `HEq` bridge identifying the `Coop` left unitor target
naturality 3-cell with `lUnitTgtNatIso`'s `.hom`.
-/

namespace CategoryTheory
namespace TriDual
namespace Coop

open CategoryTheory.TricategoryStruct
open CategoryTheory.TricategoryData
open CategoryTheory.TriDual
open Bicategory
open Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe x w v u w₁ v₁ u₁ w₂ v₂ u₂

private theorem whiskerLeft_transport₁_hom_naturality_hom_probe
    {A : Type u₁} [Bicategory.{w₁, v₁} A]
    {D : Type u₂} [Bicategory.{w₂, v₂} D]
    {P P' Q : Pseudofunctor A D} (hp : P = P')
    (E : Bicategory.Equivalence P' Q) {m n : A} (f : m ⟶ n)
    {z : D} (g : z ⟶ P'.obj m) :
    HEq
      ((whiskerLeftIso
        (hp ▸ g)
        (((hp ▸ E : Bicategory.Equivalence P Q).hom).naturality f)).hom)
      ((whiskerLeftIso g (E.hom.naturality f)).hom) := by
  subst hp
  rfl

private theorem whiskerLeft_transport₁_hom_naturality_hom_probe'
    {A : Type u₁} [Bicategory.{w₁, v₁} A]
    {D : Type u₂} [Bicategory.{w₂, v₂} D]
    {P P' Q : Pseudofunctor A D} (hp : P = P')
    (E : Bicategory.Equivalence P' Q) {m n : A} (f : m ⟶ n)
    {z : D} (g : z ⟶ P.obj m) (g' : z ⟶ P'.obj m)
    (hg : HEq g g') :
    HEq
      ((whiskerLeftIso g
        (((hp ▸ E : Bicategory.Equivalence P Q).hom).naturality f)).hom)
      ((whiskerLeftIso g' (E.hom.naturality f)).hom) := by
  subst hp
  cases hg
  rfl

private theorem whiskerRight_transport₁_hom_app_hom_probe
    {A : Type u₁} [Bicategory.{w₁, v₁} A]
    {D : Type u₂} [Bicategory.{w₂, v₂} D]
    {P P' Q : Pseudofunctor A D} (hp : P = P')
    (E : Bicategory.Equivalence P' Q) (m : A)
    {z : D} {r s : z ⟶ P.obj m} {r' s' : z ⟶ P'.obj m}
    (hr : HEq r r') (hs : HEq s s') (k : r ⟶ s) (k' : r' ⟶ s')
    (hk : HEq k k') :
    HEq
      (k ▷ ((hp ▸ E : Bicategory.Equivalence P Q).hom.app m))
      (k' ▷ E.hom.app m) := by
  subst hp
  cases hr
  cases hs
  cases hk
  rfl

variable {B : Type u} [TricategoryData.{x, w, v, u} B]

private abbrev CoopHomProbe {a b : B} (f0 f1 : a ⟶ b) :=
  @Quiver.Hom ((of a : Coop B) ⟶ of b)
    (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ b) _).toQuiver f0 f1

private noncomputable abbrev CoopCellCategoryProbe {a b : B} (f g : a ⟶ b) :=
  @Bicategory.homCategory ((of a : Coop B) ⟶ of b)
    (@TricategoryStruct.homBicategory (Coop B)
      (TriDual.Coop.tricategoryData (B := B)).toTricategoryStruct (of a) (of b)) f g

private abbrev BCellCategoryProbe {a b : B} (f g : a ⟶ b) :=
  @Bicategory.homCategory (a ⟶ b)
    (@TricategoryStruct.homBicategory B
      (inferInstance : TricategoryData.{x, w, v, u} B).toTricategoryStruct a b) f g

private abbrev CoopCellIsoProbe {a b : B} {f g : a ⟶ b}
    (p q : CoopHomProbe f g) :=
  @Iso (CoopHomProbe f g) (CoopCellCategoryProbe f g) p q

private abbrev BCellIsoProbe {a b : B} {f g : a ⟶ b}
    (p q : CoopHomProbe f g) :=
  @Iso (g ⟶ f) (BCellCategoryProbe g f) p q

private noncomputable def homIsoDataProbe {a b : B} {f g : a ⟶ b}
    {p q : CoopHomProbe f g} (e : CoopCellIsoProbe p q) : BCellIsoProbe q p :=
  @_root_.CategoryTheory.Coop.homIso (a ⟶ b)
    (@TricategoryStruct.homBicategory B
      (inferInstance : TricategoryData.{x, w, v, u} B).toTricategoryStruct a b)
    f g p q e

private theorem homIso_bicategoricalIsoComp_of_probe
    {X : Type u} [Bicategory.{w, v} X]
    {a b : _root_.CategoryTheory.Coop X} {f g h i : a ⟶ b}
    (c : BicategoricalCoherence g h) (e : f ≅ g) (k : h ≅ i) :
    _root_.CategoryTheory.Coop.homIso
      (@bicategoricalIsoComp (_root_.CategoryTheory.Coop X)
        _root_.CategoryTheory.Coop.bicategory a b f g h i c e k) =
      _root_.CategoryTheory.Coop.homIso k ≪≫
        _root_.CategoryTheory.Coop.homIso c.iso ≪≫
        _root_.CategoryTheory.Coop.homIso e := by
  apply Iso.ext
  dsimp only [bicategoricalIsoComp, Iso.trans_hom,
    _root_.CategoryTheory.Coop.homIso,
    _root_.CategoryTheory.Coop.homCategory, CategoryStruct.comp]
  exact Category.assoc _ _ _

private theorem homIso_coherence_assoc'
    {X : Type u} [Bicategory.{w, v} X]
    {x y z t : _root_.CategoryTheory.Coop X}
    (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t) :
    _root_.CategoryTheory.Coop.homIso
      (⊗𝟙 : (p ≫ q ≫ r) ≅ ((p ≫ q) ≫ r)) =
      (⊗𝟙 : (_root_.CategoryTheory.Coop.toB r ≫
        _root_.CategoryTheory.Coop.toB q ≫ _root_.CategoryTheory.Coop.toB p) ≅
        ((_root_.CategoryTheory.Coop.toB r ≫ _root_.CategoryTheory.Coop.toB q) ≫
          _root_.CategoryTheory.Coop.toB p)) := by
  apply Iso.ext
  dsimp only [_root_.CategoryTheory.Coop.homIso]
  simp only [BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso,
    whiskerRightIso_hom, Bicategory.id_whiskerRight,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.id_comp]
  dsimp only [_root_.CategoryTheory.Coop.bicategory,
    _root_.CategoryTheory.Coop.toB,
    _root_.CategoryTheory.Coop.homCategory, CategoryStruct.comp]
  simp only [Category.id_comp]
  rfl

private theorem homIso_coherence_assoc
    {X : Type u} [Bicategory.{w, v} X]
    {x y z t : _root_.CategoryTheory.Coop X}
    (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t) :
    _root_.CategoryTheory.Coop.homIso
      (⊗𝟙 : ((p ≫ q) ≫ r) ≅ (p ≫ q ≫ r)) =
      (⊗𝟙 : ((_root_.CategoryTheory.Coop.toB r ≫
        _root_.CategoryTheory.Coop.toB q) ≫ _root_.CategoryTheory.Coop.toB p) ≅
        (_root_.CategoryTheory.Coop.toB r ≫ _root_.CategoryTheory.Coop.toB q ≫
          _root_.CategoryTheory.Coop.toB p)) := by
  apply Iso.ext
  dsimp only [_root_.CategoryTheory.Coop.homIso]
  exact _root_.CategoryTheory.Coop.coherence_assoc p q r

private theorem homIso_coherence_assoc'_hom_of_eq
    {X : Type u} [Bicategory.{w, v} X]
    {x y z t : _root_.CategoryTheory.Coop X}
    (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t)
    (p' : _root_.CategoryTheory.Coop.unob y ⟶
      _root_.CategoryTheory.Coop.unob x)
    (q' : _root_.CategoryTheory.Coop.unob z ⟶
      _root_.CategoryTheory.Coop.unob y)
    (r' : _root_.CategoryTheory.Coop.unob t ⟶
      _root_.CategoryTheory.Coop.unob z)
    (hp : _root_.CategoryTheory.Coop.toB p = p')
    (hq : _root_.CategoryTheory.Coop.toB q = q')
    (hr : _root_.CategoryTheory.Coop.toB r = r') :
    HEq
      ((_root_.CategoryTheory.Coop.homIso
        (⊗𝟙 : (p ≫ q ≫ r) ≅ ((p ≫ q) ≫ r))).hom)
      ((⊗𝟙 : (r' ≫ q' ≫ p') ≅ ((r' ≫ q') ≫ p')).hom) := by
  subst p'
  subst q'
  subst r'
  exact heq_of_eq (congrArg Iso.hom
    (homIso_coherence_assoc' p q r))

private theorem homIso_coherence_assoc_hom_of_eq
    {X : Type u} [Bicategory.{w, v} X]
    {x y z t : _root_.CategoryTheory.Coop X}
    (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t)
    (p' : _root_.CategoryTheory.Coop.unob y ⟶
      _root_.CategoryTheory.Coop.unob x)
    (q' : _root_.CategoryTheory.Coop.unob z ⟶
      _root_.CategoryTheory.Coop.unob y)
    (r' : _root_.CategoryTheory.Coop.unob t ⟶
      _root_.CategoryTheory.Coop.unob z)
    (hp : _root_.CategoryTheory.Coop.toB p = p')
    (hq : _root_.CategoryTheory.Coop.toB q = q')
    (hr : _root_.CategoryTheory.Coop.toB r = r') :
    HEq
      ((_root_.CategoryTheory.Coop.homIso
        (⊗𝟙 : ((p ≫ q) ≫ r) ≅ (p ≫ q ≫ r))).hom)
      ((⊗𝟙 : ((r' ≫ q') ≫ p') ≅ (r' ≫ q' ≫ p')).hom) := by
  subst p'
  subst q'
  subst r'
  exact heq_of_eq (congrArg Iso.hom
    (homIso_coherence_assoc p q r))

private theorem homIso_comp4_of
    {X : Type u} [Bicategory.{w, v} X]
    {a b : _root_.CategoryTheory.Coop X}
    {f0 f1 f2 f3 f4 f5 f6 f7 : a ⟶ b}
    (c1 : BicategoricalCoherence f1 f2)
    (c2 : BicategoricalCoherence f3 f4)
    (c3 : BicategoricalCoherence f5 f6)
    (e0 : f0 ≅ f1) (e1 : f2 ≅ f3) (e2 : f4 ≅ f5) (e3 : f6 ≅ f7) :
    _root_.CategoryTheory.Coop.homIso
      (@bicategoricalIsoComp (_root_.CategoryTheory.Coop X)
        _root_.CategoryTheory.Coop.bicategory a b f0 f1 f2 f7 c1 e0
        (@bicategoricalIsoComp (_root_.CategoryTheory.Coop X)
          _root_.CategoryTheory.Coop.bicategory a b f2 f3 f4 f7 c2 e1
          (@bicategoricalIsoComp (_root_.CategoryTheory.Coop X)
            _root_.CategoryTheory.Coop.bicategory a b f4 f5 f6 f7 c3 e2 e3))) =
      _root_.CategoryTheory.Coop.homIso e3 ≪≫
        _root_.CategoryTheory.Coop.homIso c3.iso ≪≫
        (_root_.CategoryTheory.Coop.homIso e2 ≪≫
          _root_.CategoryTheory.Coop.homIso c2.iso ≪≫
          (_root_.CategoryTheory.Coop.homIso e1 ≪≫
            _root_.CategoryTheory.Coop.homIso c1.iso ≪≫
            _root_.CategoryTheory.Coop.homIso e0)) := by
  rw [homIso_bicategoricalIsoComp_of_probe,
    homIso_bicategoricalIsoComp_of_probe,
    homIso_bicategoricalIsoComp_of_probe]
  simp only [Iso.trans_assoc]

private def lUnitInvNatProbe
    {a b : B} {f0 f1 : a ⟶ b} (u1 : f1 ⟶ f0) :
    u1 ≫ lUnit₂Inv f0 ≅ lUnit₂Inv f1 ≫ (𝟙 a ◁ₜ u1) :=
  ((TricategoryData.leftUnitor (B := B) (a := a) (b := b)).inv).naturality u1

private def assocInvNatProbe
    {a b c d : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c} {h0 h1 : c ⟶ d}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) (u3 : h1 ⟶ h0) :
    (u1 ⊗ₜ (u2 ⊗ₜ u3)) ≫ assoc₂Inv f0 g0 h0 ≅
      assoc₂Inv f1 g1 h1 ≫ ((u1 ⊗ₜ u2) ⊗ₜ u3) :=
  ((TricategoryData.associator (B := B)
    (a := a) (b := b) (c := c) (d := d)).inv).naturality
      (a := (f1, g1, h1)) (b := (f0, g0, h0)) (u1, u2, u3)

private noncomputable def lUnitEquivCoopProbe {a c : B} :=
  Pseudofunctor.equivalenceCoop
    (TricategoryData.leftUnitor (B := B) (a := a) (b := c)).symm'

private theorem transport₁_hom_naturality_hom_aux
    {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
    {P P' Q : Pseudofunctor A D} (hp : P = P')
    (E : Bicategory.Equivalence P' Q) {x y : A} (f : x ⟶ y) :
    HEq ((hp ▸ E : Bicategory.Equivalence P Q).hom.naturality f).hom
      ((E.hom.naturality f).hom) := by
  subst hp
  rfl

private theorem lUnitTgt_factor₁_hom
    {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    HEq
      (_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ c))
        (whiskerLeftIso
          (@TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
            (of a) (of a) (of b) (of c) (𝟙 (of a)) f0 g0)
          (@TricategoryData.lUnitNat (Coop B) Coop.tricategoryData
            (of a) (of c) (f0 ≫ g0) (f1 ≫ g1) (u1 ⊗ₜ u2)))).hom
      (whiskerRightIso (lUnitInvNatProbe (u1 ⊗ₜ u2))
        (assoc₂Inv (B := B) (𝟙 a) f0 g0)).hom := by
  change HEq
    ((whiskerLeftIso
      (@TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
        (of a) (of a) (of b) (of c) (𝟙 (of a)) f0 g0)
      (@TricategoryData.lUnitNat (Coop B) Coop.tricategoryData
        (of a) (of c) (f0 ≫ g0) (f1 ≫ g1) (u1 ⊗ₜ u2))).hom) _
  unfold TricategoryData.lUnitNat
  have h := whiskerLeft_transport₁_hom_naturality_hom_probe'
    (hp := unitL_coop (B := B) (a := a) (b := c))
    (E := lUnitEquivCoopProbe (B := B) (a := a) (c := c))
    (f := u1 ⊗ₜ u2)
    (g := @TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
      (of a) (of a) (of b) (of c) (𝟙 (of a)) f0 g0)
    (g' := @TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
      (of a) (of a) (of b) (of c) (𝟙 (of a)) f0 g0)
    (hg := HEq.rfl)
  exact h.trans (by rfl)

private theorem lUnitTgt_factor₂_hom
    {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    HEq
      (_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ c))
        (whiskerRightIso
          (@TricategoryData.assocNat (Coop B) Coop.tricategoryData
            (of a) (of a) (of b) (of c)
            (𝟙 (of a)) (𝟙 (of a)) f0 f1 g0 g1
            (𝟙 (𝟙 (of a))) u1 u2)
          (@TricategoryData.lUnit₂ (Coop B) Coop.tricategoryData
            (of a) (of c) (f1 ≫ g1)))).hom
      (whiskerLeftIso (lUnit₂Inv (B := B) (f1 ≫ g1))
        (assocInvNatProbe (𝟙 (𝟙 a)) u1 u2)).hom := by
  dsimp only [homIsoDataProbe, _root_.CategoryTheory.Coop.homIso]
  simp only [whiskerRightIso_hom, whiskerLeftIso_hom]
  unfold TricategoryData.lUnit₂
  have h := whiskerRight_transport₁_hom_app_hom_probe
    (hp := unitL_coop (B := B) (a := a) (b := c))
    (E := lUnitEquivCoopProbe (B := B) (a := a) (c := c))
    (m := f1 ≫ g1)
    (hr := HEq.rfl) (hs := HEq.rfl)
    (k := (@TricategoryData.assocNat (Coop B) Coop.tricategoryData
      (of a) (of a) (of b) (of c)
      (𝟙 (of a)) (𝟙 (of a)) f0 f1 g0 g1
      (𝟙 (𝟙 (of a))) u1 u2).hom)
    (k' := (@TricategoryData.assocNat (Coop B) Coop.tricategoryData
      (of a) (of a) (of b) (of c)
      (𝟙 (of a)) (𝟙 (of a)) f0 f1 g0 g1
      (𝟙 (𝟙 (of a))) u1 u2).hom)
    (hk := HEq.rfl)
  exact h.trans (by rfl)

private theorem toB_lUnitTgt_comp
    {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    _root_.CategoryTheory.Coop.toB
        (@CategoryStruct.comp ((of a : Coop B) ⟶ of c)
          (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ c) _)
          ((𝟙 (of a) ≫ f0) ≫ g0) (𝟙 (of a) ≫ (f0 ≫ g0)) (f1 ≫ g1)
          (@TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
            (of a) (of a) (of b) (of c) (𝟙 (of a)) f0 g0)
          (@CategoryStruct.comp ((of a : Coop B) ⟶ of c)
            (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ c) _)
            (𝟙 (of a) ≫ (f0 ≫ g0)) (f0 ≫ g0) (f1 ≫ g1)
            (@TricategoryData.lUnit₂ (Coop B) Coop.tricategoryData
              (of a) (of c) (f0 ≫ g0))
            (@TricategoryStruct.tensor₂ (Coop B)
              Coop.tricategoryData.toTricategoryStruct
              (of a) (of b) (of c) f0 f1 g0 g1 u1 u2))) =
      ((u1 ⊗ₜ u2) ≫ lUnit₂Inv (f0 ≫ g0)) ≫
        assoc₂Inv (𝟙 a) f0 g0 := by
  rw! (castMode := .all) [assoc₂_coop (B := B) (𝟙 (of a)) f0 g0,
    lUnit₂_coop (B := B)
      (show (of a : Coop B) ⟶ of c from f0 ≫ g0)]
  dsimp only [_root_.CategoryTheory.Coop.toB,
    _root_.CategoryTheory.Coop.categoryStruct, CategoryStruct.comp]
  rfl

private theorem toB_lUnitTgt_comp_right
    {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    _root_.CategoryTheory.Coop.toB
        (@CategoryStruct.comp ((of a : Coop B) ⟶ of c)
          (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ c) _)
          ((𝟙 (of a) ≫ f0) ≫ g0) (f0 ≫ g0) (f1 ≫ g1)
          (lUnitTgt (B := Coop B) f0 g0)
          (@TricategoryStruct.tensor₂ (Coop B)
            Coop.tricategoryData.toTricategoryStruct
            (of a) (of b) (of c) f0 f1 g0 g1 u1 u2)) =
      (u1 ⊗ₜ u2) ≫ lUnit₂Inv (f0 ≫ g0) ≫
        assoc₂Inv (𝟙 a) f0 g0 := by
  rw! (castMode := .all) [lUnitTgt_coop (B := B) f0 g0]
  dsimp only [_root_.CategoryTheory.Coop.toB,
    _root_.CategoryTheory.Coop.categoryStruct, CategoryStruct.comp]
  rfl

private theorem toB_comp_lUnitTgt
    {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    _root_.CategoryTheory.Coop.toB
        (@CategoryStruct.comp ((of a : Coop B) ⟶ of c)
          (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ c) _)
          ((𝟙 (of a) ≫ f0) ≫ g0) ((𝟙 (of a) ≫ f1) ≫ g1) (f1 ≫ g1)
          ((𝟙 (of a) ◁ₜ u1) ⊗ₜ u2)
          (lUnitTgt (B := Coop B) f1 g1)) =
      (lUnit₂Inv (f1 ≫ g1) ≫ assoc₂Inv (𝟙 a) f1 g1) ≫
        ((𝟙 a ◁ₜ u1) ⊗ₜ u2) := by
  rw! (castMode := .all) [lUnitTgt_coop (B := B) f1 g1]
  dsimp only [_root_.CategoryTheory.Coop.toB,
    _root_.CategoryTheory.Coop.categoryStruct, CategoryStruct.comp]
  rfl

private theorem toB_lUnit_middle
    {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    _root_.CategoryTheory.Coop.toB
        (@CategoryStruct.comp ((of a : Coop B) ⟶ of c)
          (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ c) _)
          ((𝟙 (of a) ≫ f0) ≫ g0) (𝟙 (of a) ≫ (f0 ≫ g0)) (f1 ≫ g1)
          (@TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
            (of a) (of a) (of b) (of c) (𝟙 (of a)) f0 g0)
          (@CategoryStruct.comp ((of a : Coop B) ⟶ of c)
            (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ c) _)
            (𝟙 (of a) ≫ (f0 ≫ g0)) (𝟙 (of a) ≫ (f1 ≫ g1)) (f1 ≫ g1)
            (@TricategoryStruct.whiskerLeft₂ (Coop B)
              Coop.tricategoryData.toTricategoryStruct
              (of a) (of a) (of c) (𝟙 (of a)) (f0 ≫ g0) (f1 ≫ g1)
              (@TricategoryStruct.tensor₂ (Coop B)
                Coop.tricategoryData.toTricategoryStruct
                (of a) (of b) (of c) f0 f1 g0 g1 u1 u2))
            (@TricategoryData.lUnit₂ (Coop B) Coop.tricategoryData
              (of a) (of c) (f1 ≫ g1)))) =
      (lUnit₂Inv (f1 ≫ g1) ≫ (𝟙 a ◁ₜ (u1 ⊗ₜ u2))) ≫
        assoc₂Inv (𝟙 a) f0 g0 := by
  rw! (castMode := .all) [assoc₂_coop (B := B) (𝟙 (of a)) f0 g0,
    lUnit₂_coop (B := B)
      (show (of a : Coop B) ⟶ of c from f1 ≫ g1)]
  dsimp only [_root_.CategoryTheory.Coop.toB,
    _root_.CategoryTheory.Coop.categoryStruct, CategoryStruct.comp]
  rfl

private theorem toB_lUnit_assoc_middle
    {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    _root_.CategoryTheory.Coop.toB
        (@CategoryStruct.comp ((of a : Coop B) ⟶ of c)
          (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ c) _)
          ((𝟙 (of a) ≫ f0) ≫ g0) (𝟙 (of a) ≫ (f1 ≫ g1)) (f1 ≫ g1)
          (@CategoryStruct.comp ((of a : Coop B) ⟶ of c)
            (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ c) _)
            ((𝟙 (of a) ≫ f0) ≫ g0) (𝟙 (of a) ≫ (f0 ≫ g0))
              (𝟙 (of a) ≫ (f1 ≫ g1))
            (@TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
              (of a) (of a) (of b) (of c) (𝟙 (of a)) f0 g0)
            (𝟙 (of a) ◁ₜ (u1 ⊗ₜ u2)))
          (@TricategoryData.lUnit₂ (Coop B) Coop.tricategoryData
            (of a) (of c) (f1 ≫ g1))) =
      lUnit₂Inv (f1 ≫ g1) ≫
        (𝟙 a ◁ₜ (u1 ⊗ₜ u2)) ≫ assoc₂Inv (𝟙 a) f0 g0 := by
  rw! (castMode := .all) [assoc₂_coop (B := B) (𝟙 (of a)) f0 g0,
    lUnit₂_coop (B := B)
      (show (of a : Coop B) ⟶ of c from f1 ≫ g1)]
  dsimp only [_root_.CategoryTheory.Coop.toB,
    _root_.CategoryTheory.Coop.categoryStruct, CategoryStruct.comp]
  rfl

private theorem toB_lUnit_assoc_source
    {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    _root_.CategoryTheory.Coop.toB
        (@CategoryStruct.comp ((of a : Coop B) ⟶ of c)
          (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ c) _)
          ((𝟙 (of a) ≫ f0) ≫ g0) (𝟙 (of a) ≫ (f1 ≫ g1)) (f1 ≫ g1)
          (@CategoryStruct.comp ((of a : Coop B) ⟶ of c)
            (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ c) _)
            ((𝟙 (of a) ≫ f0) ≫ g0) ((𝟙 (of a) ≫ f1) ≫ g1)
              (𝟙 (of a) ≫ (f1 ≫ g1))
            ((𝟙 (of a) ◁ₜ u1) ⊗ₜ u2)
            (@TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
              (of a) (of a) (of b) (of c) (𝟙 (of a)) f1 g1))
          (@TricategoryData.lUnit₂ (Coop B) Coop.tricategoryData
            (of a) (of c) (f1 ≫ g1))) =
      lUnit₂Inv (f1 ≫ g1) ≫ assoc₂Inv (𝟙 a) f1 g1 ≫
        ((𝟙 a ◁ₜ u1) ⊗ₜ u2) := by
  rw! (castMode := .all) [assoc₂_coop (B := B) (𝟙 (of a)) f1 g1,
    lUnit₂_coop (B := B)
      (show (of a : Coop B) ⟶ of c from f1 ≫ g1)]
  dsimp only [_root_.CategoryTheory.Coop.toB,
    _root_.CategoryTheory.Coop.categoryStruct, CategoryStruct.comp]
  rfl

private theorem homIso_refl_hom_of_eq
    {X : Type u} [Bicategory.{w, v} X]
    {a b : _root_.CategoryTheory.Coop X} (p : a ⟶ b)
    {q : _root_.CategoryTheory.Coop.unob b ⟶
      _root_.CategoryTheory.Coop.unob a}
    (h : _root_.CategoryTheory.Coop.toB p = q) :
    HEq
      ((_root_.CategoryTheory.Coop.homIso (Iso.refl p)).hom)
      ((Iso.refl q).hom) := by
  subst q
  rw [_root_.CategoryTheory.Coop.homIso_refl]

-- Whole-pasting composite for the left-unitor target; the factors above give its components.
private def lUnitTgtNatIsoForward
    {T : Type u} [TricategoryData.{x, w, v, u} T]
    {a b c : T} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (u1 : f ⟶ f') (u2 : g ⟶ g') :
    (((𝟙 a ◁ₜ u1) ⊗ₜ u2) ≫ lUnitTgt f' g') ≅
      lUnitTgt f g ≫ (u1 ⊗ₜ u2) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (TricategoryData.assocNat (𝟙 (𝟙 a)) u1 u2)
      (lUnit₂ (f' ≫ g')) ≪⊗≫
    whiskerLeftIso (α_ₜ (𝟙 a) f g) (TricategoryData.lUnitNat (u1 ⊗ₜ u2)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
-- Heavy elaboration of transported bicategorical coherences.

/-- The `Coop` left-unitor-target naturality 3-cell is the `.hom` of `lUnitTgtNatIso`. -/
theorem lUnitTgtNat_coop_hom
    {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    HEq
      (@TricategoryData.lUnitTgtNat (Coop B) Coop.tricategoryData
        (a := of a) (b := of b) (c := of c)
        (f := f0) (f' := f1) (g := g0) (g' := g1) u1 u2)
      (lUnitTgtNatIso (B := B) u1 u2).hom := by
  change HEq
    ((_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ c))
      (@lUnitTgtNatIsoForward (Coop B) Coop.tricategoryData
        (of a) (of b) (of c) f0 f1 g0 g1 u1 u2)).hom) _
  unfold lUnitTgtNatIsoForward
  refine (heq_of_eq (congrArg Iso.hom
    (homIso_comp4_of (X := ((a : B) ⟶ c)) _ _ _ _ _ _ _))).trans ?_
  unfold lUnitTgtNatIso bicategoricalIsoComp
  simp only [Iso.trans_hom]
  rw! (castMode := .all) [lUnitTgt_factor₁_hom u1 u2,
    lUnitTgt_factor₂_hom u1 u2]
  congr 1
  case e_3 => exact toB_lUnitTgt_comp_right u1 u2
  case e_4 => exact toB_lUnitTgt_comp_right u1 u2
  case e_5 => exact toB_comp_lUnitTgt u1 u2
  case e_6 =>
    exact homIso_refl_hom_of_eq _
      (toB_lUnitTgt_comp_right u1 u2)
  case e_7 =>
    congr 1
    case e_3 => exact toB_lUnitTgt_comp_right u1 u2
    case e_4 => exact toB_lUnitTgt_comp u1 u2
    case e_5 => exact toB_comp_lUnitTgt u1 u2
    case e_6 =>
      exact homIso_coherence_assoc'_hom_of_eq (X := ((a : B) ⟶ c))
        (@TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
          (of a) (of a) (of b) (of c) (𝟙 (of a)) f0 g0)
        (@TricategoryData.lUnit₂ (Coop B) Coop.tricategoryData
          (of a) (of c) (f0 ≫ g0))
        (@TricategoryStruct.tensor₂ (Coop B)
          Coop.tricategoryData.toTricategoryStruct
          (of a) (of b) (of c) f0 f1 g0 g1 u1 u2)
        (assoc₂Inv (𝟙 a) f0 g0)
        (lUnit₂Inv (f0 ≫ g0))
        (u1 ⊗ₜ u2)
        (assoc₂_coop (B := B) (𝟙 (of a)) f0 g0)
        (lUnit₂_coop (B := B)
          (show (of a : Coop B) ⟶ of c from f0 ≫ g0))
        rfl
    case e_7 =>
      congr 1
      case e_3 => exact toB_lUnitTgt_comp u1 u2
      case e_4 => exact toB_lUnit_middle u1 u2
      case e_5 => exact toB_comp_lUnitTgt u1 u2
      case e_6 => exact cast_heq _ _
      case e_7 =>
        congr 1
        case e_3 => exact toB_lUnit_middle u1 u2
        case e_4 => exact toB_lUnit_assoc_middle u1 u2
        case e_5 => exact toB_comp_lUnitTgt u1 u2
        case e_6 =>
          exact homIso_coherence_assoc_hom_of_eq
            (X := ((a : B) ⟶ c))
            (@TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
              (of a) (of a) (of b) (of c) (𝟙 (of a)) f0 g0)
            (@TricategoryStruct.whiskerLeft₂ (Coop B)
              Coop.tricategoryData.toTricategoryStruct
              (of a) (of a) (of c) (𝟙 (of a)) (f0 ≫ g0) (f1 ≫ g1)
              (@TricategoryStruct.tensor₂ (Coop B)
                Coop.tricategoryData.toTricategoryStruct
                (of a) (of b) (of c) f0 f1 g0 g1 u1 u2))
            (@TricategoryData.lUnit₂ (Coop B) Coop.tricategoryData
              (of a) (of c) (f1 ≫ g1))
            (assoc₂Inv (𝟙 a) f0 g0)
            (𝟙 a ◁ₜ (u1 ⊗ₜ u2))
            (lUnit₂Inv (f1 ≫ g1))
            (assoc₂_coop (B := B) (𝟙 (of a)) f0 g0)
            rfl
            (lUnit₂_coop (B := B)
              (show (of a : Coop B) ⟶ of c from f1 ≫ g1))
        case e_7 =>
          congr 1
          case e_3 => exact toB_lUnit_assoc_middle u1 u2
          case e_4 => exact toB_lUnit_assoc_source u1 u2
          case e_5 => exact toB_comp_lUnitTgt u1 u2
          case e_6 => exact cast_heq _ _
          case e_7 =>
            congr 1
            case e_3 => exact toB_lUnit_assoc_source u1 u2
            case e_4 => exact toB_comp_lUnitTgt u1 u2
            case e_5 => exact toB_comp_lUnitTgt u1 u2
            case e_6 =>
              exact homIso_coherence_assoc'_hom_of_eq
                (X := ((a : B) ⟶ c))
                ((𝟙 (of a) ◁ₜ u1) ⊗ₜ u2)
                (@TricategoryData.assoc₂ (Coop B) Coop.tricategoryData
                  (of a) (of a) (of b) (of c) (𝟙 (of a)) f1 g1)
                (@TricategoryData.lUnit₂ (Coop B) Coop.tricategoryData
                  (of a) (of c) (f1 ≫ g1))
                ((𝟙 a ◁ₜ u1) ⊗ₜ u2)
                (assoc₂Inv (𝟙 a) f1 g1)
                (lUnit₂Inv (f1 ≫ g1))
                rfl
                (assoc₂_coop (B := B) (𝟙 (of a)) f1 g1)
                (lUnit₂_coop (B := B)
                  (show (of a : Coop B) ⟶ of c from f1 ≫ g1))
            case e_7 =>
              exact homIso_refl_hom_of_eq _
                (toB_comp_lUnitTgt u1 u2)

/-- The `Coop` left-unitor naturality 3-cell is `HEq` to the `.hom` of the
B-side inverse naturality via `CategoryTheory.Coop.homIso`. -/
theorem lUnitNat_coop_hom {a b : B} {f0 f1 : a ⟶ b} (u : f1 ⟶ f0) :
    HEq
      (_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ b))
        (@TricategoryData.lUnitNat (Coop B) Coop.tricategoryData
          (a := of a) (b := of b) (f := f0) (f' := f1) u)).hom
      (lUnitInvNatProbe (B := B) (a := a) (b := b) (f0 := f0) (f1 := f1) u).hom := by
  unfold TricategoryData.lUnitNat
  have h_transport : HEq
      ((unitL_coop (B := B) (a := a) (b := b) ▸
        (lUnitEquivCoopProbe (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _)).hom.naturality u)
      ((lUnitEquivCoopProbe (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _).hom.naturality u) :=
    Pseudofunctor.transport₁_hom_naturality (hp := unitL_coop (B := B) (a := a) (b := b))
      (E := (lUnitEquivCoopProbe (B := B) (a := a) (c := b) : Bicategory.Equivalence _ _)) (f := u)
  have h_homIso : HEq
      ((_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ b))
        ((unitL_coop (B := B) (a := a) (b := b) ▸
          (lUnitEquivCoopProbe (B := B) (a := a) (c := b) :
            Bicategory.Equivalence _ _)).hom.naturality
          u)).hom)
      (((unitL_coop (B := B) (a := a) (b := b) ▸
        (lUnitEquivCoopProbe (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _)).hom.naturality
          u).hom) :=
    HEq.rfl
  have h_transport_hom : HEq
      (((unitL_coop (B := B) (a := a) (b := b) ▸
        (lUnitEquivCoopProbe (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _)).hom.naturality
          u).hom)
      (((lUnitEquivCoopProbe (B := B) (a := a) (c := b) : Bicategory.Equivalence _ _).hom.naturality
          u).hom) := by
    have _hPrim := h_transport
    exact transport₁_hom_naturality_hom_aux
      (hp := unitL_coop (B := B) (a := a) (b := b))
      (E := (lUnitEquivCoopProbe (B := B) (a := a) (c := b) : Bicategory.Equivalence _ _)) (f := u)
  have h_coop : HEq
      (((lUnitEquivCoopProbe (B := B) (a := a) (c := b) : Bicategory.Equivalence _ _).hom.naturality
          u).hom)
      ((lUnitInvNatProbe (B := B) (a := a) (b := b) (f0 := f0) (f1 := f1) u).hom) := by
    unfold lUnitEquivCoopProbe lUnitInvNatProbe
    rfl
  exact h_homIso.trans (h_transport_hom.trans h_coop)

end Coop
end TriDual
end CategoryTheory
