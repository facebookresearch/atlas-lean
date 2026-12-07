/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.Components
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.SquareTensor
import MathlibExt.CategoryTheory.Bicategory.Duality.Coop.Coherence

/-!
# `T^{coop}` naturality isomorphisms

This module provides eight B-side inverse-pasting isomorphisms for the
coopposite tricategory: source and target pastings for the pentagonator, for
the unit constraint, and for the left and right unitor constraints.

Alongside the isomorphisms, this module provides the `HEq` bridge identifying
the `Coop` pentagonator target naturality 3-cell with `pentTgtNatIso`'s `.hom`.
The remaining bridges are not part of this module.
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

universe x w v u

private def assocInvNat (B : Type u) [TricategoryData.{x, w, v, u} B]
    {a b c d : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c} {h0 h1 : c ⟶ d}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) (u3 : h1 ⟶ h0) :
    (u1 ⊗ₜ (u2 ⊗ₜ u3)) ≫ assoc₂Inv f0 g0 h0 ≅
      assoc₂Inv f1 g1 h1 ≫ ((u1 ⊗ₜ u2) ⊗ₜ u3) :=
  ((TricategoryData.associator (B:=B) (a:=a) (b:=b) (c:=c) (d:=d)).inv).naturality
    (a:= (f1,g1,h1)) (b:= (f0,g0,h0)) (u1, u2, u3)

private def lUnitInvNat (B : Type u) [TricategoryData.{x, w, v, u} B]
    {a b : B} {f0 f1 : a ⟶ b} (u1 : f1 ⟶ f0) :
    u1 ≫ lUnit₂Inv f0 ≅ lUnit₂Inv f1 ≫ (𝟙 a ◁ₜ u1) :=
  ((TricategoryData.leftUnitor (B:=B) (a:=a) (b:=b)).inv).naturality u1

private def rUnitHomNat (B : Type u) [TricategoryData.{x, w, v, u} B]
    {a b : B} {f0 f1 : a ⟶ b} (u1 : f1 ⟶ f0) :
    (u1 ▷ₜ 𝟙 b) ≫ rUnit₂ f0 ≅ rUnit₂ f1 ≫ u1 :=
  ((TricategoryData.rightUnitor (B:=B) (a:=a) (b:=b)).hom).naturality u1

variable {B : Type u} [TricategoryData.{x, w, v, u} B]

variable {a b c d e : B}
variable {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c} {h0 h1 : c ⟶ d} {i0 i1 : d ⟶ e}

private def pentTgtNatIsoForward
    {T : Type u} [TricategoryData.{x, w, v, u} T]
    {a b c d e : T} {f f' : a ⟶ b} {g g' : b ⟶ c}
    {h h' : c ⟶ d} {i i' : d ⟶ e}
    (u1 : f ⟶ f') (u2 : g ⟶ g') (u3 : h ⟶ h') (u4 : i ⟶ i') :
    (((u1 ⊗ₜ u2) ⊗ₜ u3) ⊗ₜ u4) ≫ pentTgt f' g' h' i' ≅
      pentTgt f g h i ≫ (u1 ⊗ₜ (u2 ⊗ₜ (u3 ⊗ₜ u4))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (TricategoryData.assocNat (u1 ⊗ₜ u2) u3 u4)
      (α_ₜ f' g' (h' ≫ i')) ≪⊗≫
    whiskerLeftIso (α_ₜ (f ≫ g) h i) (TricategoryData.assocNat u1 u2 (u3 ⊗ₜ u4)) ≪⊗≫
    Iso.refl _

private theorem homIso_bicategoricalIsoComp_of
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
  rw [homIso_bicategoricalIsoComp_of, homIso_bicategoricalIsoComp_of,
    homIso_bicategoricalIsoComp_of]
  simp only [Iso.trans_assoc]

public section

/-- B-side inverse pasting for pentagonator source naturality in `Coop`. -/
def pentSrcNatIso (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) (u3 : h1 ⟶ h0) (u4 : i1 ⟶ i0) :
    (u1 ⊗ₜ (u2 ⊗ₜ (u3 ⊗ₜ u4))) ≫
        (((f0 ◁ₜ assoc₂Inv g0 h0 i0) ≫ assoc₂Inv f0 (g0 ≫ h0) i0) ≫
          (assoc₂Inv f0 g0 h0 ▷ₜ i0)) ≅
      ((((f1 ◁ₜ assoc₂Inv g1 h1 i1) ≫ assoc₂Inv f1 (g1 ≫ h1) i1) ≫
          (assoc₂Inv f1 g1 h1 ▷ₜ i1))) ≫
        (((u1 ⊗ₜ u2) ⊗ₜ u3) ⊗ₜ u4) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (squareTensorLeft u1 (assocInvNat B u2 u3 u4))
      ((assoc₂Inv f0 (g0 ≫ h0) i0) ≫ (assoc₂Inv f0 g0 h0 ▷ₜ i0)) ≪⊗≫
    whiskerLeftIso (f1 ◁ₜ assoc₂Inv g1 h1 i1)
      (whiskerRightIso (assocInvNat B u1 (u2 ⊗ₜ u3) u4)
        (assoc₂Inv f0 g0 h0 ▷ₜ i0)) ≪⊗≫
    whiskerLeftIso ((f1 ◁ₜ assoc₂Inv g1 h1 i1) ≫ assoc₂Inv f1 (g1 ≫ h1) i1)
      (squareTensorRight (assocInvNat B u1 u2 u3) u4) ≪⊗≫
    Iso.refl _

/-- B-side inverse pasting for pentagonator target naturality in `Coop`. -/
def pentTgtNatIso (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) (u3 : h1 ⟶ h0) (u4 : i1 ⟶ i0) :
    (u1 ⊗ₜ (u2 ⊗ₜ (u3 ⊗ₜ u4))) ≫
        (assoc₂Inv f0 g0 (h0 ≫ i0) ≫ assoc₂Inv (f0 ≫ g0) h0 i0) ≅
      (assoc₂Inv f1 g1 (h1 ≫ i1) ≫ assoc₂Inv (f1 ≫ g1) h1 i1) ≫
        (((u1 ⊗ₜ u2) ⊗ₜ u3) ⊗ₜ u4) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat B u1 u2 (u3 ⊗ₜ u4))
      (assoc₂Inv (f0 ≫ g0) h0 i0) ≪⊗≫
    whiskerLeftIso (assoc₂Inv f1 g1 (h1 ≫ i1))
      (assocInvNat B (u1 ⊗ₜ u2) u3 u4) ≪⊗≫
    Iso.refl _

/-- B-side inverse pasting for unitor source naturality in `Coop`. -/
def unitSrcNatIso {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    (u1 ⊗ₜ u2) ≫
        (((f0 ◁ₜ lUnit₂Inv (B := B) g0) ≫ assoc₂Inv (B := B) f0 (𝟙 b) g0) ≫
          (rUnit₂ (B := B) f0 ▷ₜ g0)) ≅
      ((((f1 ◁ₜ lUnit₂Inv (B := B) g1) ≫ assoc₂Inv (B := B) f1 (𝟙 b) g1) ≫
          (rUnit₂ (B := B) f1 ▷ₜ g1))) ≫ (u1 ⊗ₜ u2) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (squareTensorLeft u1 (lUnitInvNat B u2))
      ((assoc₂Inv (B := B) f0 (𝟙 b) g0) ≫ (rUnit₂ (B := B) f0 ▷ₜ g0)) ≪⊗≫
    whiskerLeftIso (f1 ◁ₜ lUnit₂Inv (B := B) g1)
      (whiskerRightIso (assocInvNat B u1 (𝟙 (𝟙 b)) u2)
        (rUnit₂ (B := B) f0 ▷ₜ g0)) ≪⊗≫
    whiskerLeftIso ((f1 ◁ₜ lUnit₂Inv (B := B) g1) ≫ assoc₂Inv (B := B) f1 (𝟙 b) g1)
      (squareTensorRight (rUnitHomNat B u1) u2) ≪⊗≫
    Iso.refl _

/-- B-side inverse pasting for unitor target naturality in `Coop`. -/
def unitTgtNatIso {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    (u1 ⊗ₜ u2) ≫ (𝟙 (f0 ≫ g0) : f0 ≫ g0 ⟶ f0 ≫ g0) ≅
      (𝟙 (f1 ≫ g1) : f1 ≫ g1 ⟶ f1 ≫ g1) ≫ (u1 ⊗ₜ u2) :=
  ρ_ (u1 ⊗ₜ u2) ≪≫ (λ_ (u1 ⊗ₜ u2)).symm

/-- B-side inverse pasting for left unitor source naturality in `Coop`. -/
def lUnitSrcNatIso {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    (u1 ⊗ₜ u2) ≫ (lUnit₂Inv f0 ▷ₜ g0) ≅
      (lUnit₂Inv f1 ▷ₜ g1) ≫ ((𝟙 a ◁ₜ u1) ⊗ₜ u2) :=
  squareTensorRight (lUnitInvNat B u1) u2

/-- B-side inverse pasting for left unitor target naturality in `Coop`. -/
def lUnitTgtNatIso {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    (u1 ⊗ₜ u2) ≫
        (lUnit₂Inv (f0 ≫ g0) ≫ assoc₂Inv (𝟙 a) f0 g0) ≅
      (lUnit₂Inv (f1 ≫ g1) ≫ assoc₂Inv (𝟙 a) f1 g1) ≫ ((𝟙 a ◁ₜ u1) ⊗ₜ u2) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (lUnitInvNat B (u1 ⊗ₜ u2))
      (assoc₂Inv (𝟙 a) f0 g0) ≪⊗≫
    whiskerLeftIso (lUnit₂Inv (f1 ≫ g1))
      (assocInvNat B (𝟙 (𝟙 a)) u1 u2) ≪⊗≫
    Iso.refl _

/-- B-side inverse pasting for right unitor source naturality in `Coop`. -/
def rUnitSrcNatIso {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    (u1 ⊗ₜ (u2 ▷ₜ 𝟙 c)) ≫ (f0 ◁ₜ rUnit₂ g0) ≅
      (f1 ◁ₜ rUnit₂ g1) ≫ (u1 ⊗ₜ u2) :=
  squareTensorLeft u1 (rUnitHomNat B u2)

/-- B-side inverse pasting for right unitor target naturality in `Coop`. -/
def rUnitTgtNatIso {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    (u1 ⊗ₜ (u2 ▷ₜ 𝟙 c)) ≫
        (assoc₂Inv f0 g0 (𝟙 c) ≫ rUnit₂ (f0 ≫ g0)) ≅
      (assoc₂Inv f1 g1 (𝟙 c) ≫ rUnit₂ (f1 ≫ g1)) ≫ (u1 ⊗ₜ u2) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat B u1 u2 (𝟙 (𝟙 c)))
      (rUnit₂ (f0 ≫ g0)) ≪⊗≫
    whiskerLeftIso (assoc₂Inv f1 g1 (𝟙 c))
      (rUnitHomNat B (u1 ⊗ₜ u2)) ≪⊗≫
    Iso.refl _

private theorem pentTgtNatIso_homIso_coop
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) (u3 : h1 ⟶ h0) (u4 : i1 ⟶ i0) :
    _root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ e))
      (@pentTgtNatIsoForward (Coop B) Coop.tricategoryData
        (of a) (of b) (of c) (of d) (of e)
        f0 f1 g0 g1 h0 h1 i0 i1 u1 u2 u3 u4) =
        pentTgtNatIso (B := B) u1 u2 u3 u4 := by
  unfold pentTgtNatIsoForward
  refine (homIso_comp4_of (X := ((a : B) ⟶ e)) _ _ _ _ _ _ _).trans ?_
  unfold pentTgtNatIso bicategoricalIsoComp
  congr 1
  congr 1
  case e_β.e_α =>
    exact homIso_coherence_assoc' (X := ((a : B) ⟶ e)) _ _ _
  case e_β =>
    congr 1
    congr 1
    case e_α =>
      exact homIso_coherence_assoc (X := ((a : B) ⟶ e)) _ _ _
    case e_β =>
      congr 1
      congr 1
      case e_α =>
        exact homIso_coherence_assoc' (X := ((a : B) ⟶ e)) _ _ _

/-- The `Coop` pentagonator target naturality 3-cell is the `.hom` of the B-side
inverse pasting `pentTgtNatIso`. -/
theorem pentTgtNat_coop_hom
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) (u3 : h1 ⟶ h0) (u4 : i1 ⟶ i0) :
    HEq
      (@TricategoryData.pentTgtNat (Coop B) Coop.tricategoryData
        (a := of a) (b := of b) (c := of c) (d := of d) (e := of e)
        (f := f0) (f' := f1) (g := g0) (g' := g1)
        (h := h0) (h' := h1) (i := i0) (i' := i1) u1 u2 u3 u4)
      (pentTgtNatIso (B := B) u1 u2 u3 u4).hom := by
  change HEq
    ((_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ e))
      (@pentTgtNatIsoForward (Coop B) Coop.tricategoryData
        (of a) (of b) (of c) (of d) (of e)
        f0 f1 g0 g1 h0 h1 i0 i1 u1 u2 u3 u4)).hom) _
  rw [pentTgtNatIso_homIso_coop]
  rfl

end

end Coop
end TriDual
end CategoryTheory
