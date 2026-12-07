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

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Mate
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.Naturality
import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.Squares
/-!
# Pointwise adjoint equivalences assemble globally

An actual strong transformation and actual pointwise adjoint equivalences whose
forward one-cells are its components determine a chosen inverse strong
transformation. The original pointwise units and counits assemble into
invertible modifications, and their actual objectwise left triangles prove the
native global left triangle.

No adjointification is used: the supplied inverse one-cells, units, and
counits remain the data of the resulting bicategorical equivalence. This file
does not assert a pseudofunctor quasi-inverse or any tricategorical coherence
field.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA wB vA vB uA uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {P Q : A ⥤ᵖ B}

/-- The forward naturality isomorphism transported so that its horizontal
edges are literally the supplied pointwise equivalence homs. -/
def pointwiseForwardNaturalityIso
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a)
    {a b : A} (f : a ⟶ b) :
    P.map f ≫ (e b).hom ≅ (e a).hom ≫ Q.map f :=
  eqToIso (congrArg (fun z => P.map f ≫ z) (hom_eq b)) ≪≫
    α.naturality f ≪≫
    eqToIso (congrArg (fun z => z ≫ Q.map f) (hom_eq a)).symm

/-- Hom word of the transported forward naturality isomorphism. -/
@[simp]
theorem pointwiseForwardNaturalityIso_hom
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a)
    {a b : A} (f : a ⟶ b) :
    (pointwiseForwardNaturalityIso α e hom_eq f).hom =
      (eqToIso (congrArg (fun z => P.map f ≫ z) (hom_eq b))).hom ≫
        (α.naturality f).hom ≫
        (eqToIso
          (congrArg (fun z => z ≫ Q.map f) (hom_eq a)).symm).hom :=
  rfl

/-- Chosen inverse naturality at a one-cell, obtained from the existing
generic inverse-naturality construction for specified equivalences. -/
def pointwiseInverseNaturalityIso
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a)
    {a b : A} (f : a ⟶ b) :
    Q.map f ≫ (e b).inv ≅ (e a).inv ≫ P.map f :=
  Bicategory.SpecifiedEquivalence.inverseNaturalityIso
    (e a).toSpecified (e b).toSpecified (P.map f) (Q.map f)
    (pointwiseForwardNaturalityIso α e hom_eq f)

/-- The inverse of the chosen inverse-naturality Iso is the native mate of
the transported forward square. -/
theorem pointwiseInverseNaturalityIso_inv
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a)
    {a b : A} (f : a ⟶ b) :
    (pointwiseInverseNaturalityIso α e hom_eq f).inv =
      Bicategory.mateEquiv (e a).toAdjunction (e b).toAdjunction
        (pointwiseForwardNaturalityIso α e hom_eq f).hom :=
  Bicategory.Equivalence.inverseNaturalityIso_inv_eq_mate
    (e a) (e b) (P.map f) (Q.map f)
      (pointwiseForwardNaturalityIso α e hom_eq f)

/-- Reindex the actual forward arbitrary-two-cell square using a free family
of one-cells. Equality elimination changes only that family, never the
pointwise equivalence records later supplied by the caller. -/
private theorem pointwiseForwardNaturalityIso_naturality_of_app_eq
    (α : P ⟶ Q) (l : ∀ a, P.obj a ⟶ Q.obj a) (hl : l = α.app)
    {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    let nf :=
      eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun hl b)) ≪≫
        α.naturality f ≪≫
        eqToIso
          (congrArg (fun z => z ≫ Q.map f) (congrFun hl a)).symm
    let ng :=
      eqToIso (congrArg (fun z => P.map g ≫ z) (congrFun hl b)) ≪≫
        α.naturality g ≪≫
        eqToIso
          (congrArg (fun z => z ≫ Q.map g) (congrFun hl a)).symm
    (P.map₂ η ▷ l b) ≫ ng.hom =
      nf.hom ≫ (l a ◁ Q.map₂ η) := by
  subst l
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  exact α.naturality_naturality η

/-- Arbitrary-2-cell naturality of the chosen inverse squares.  This is the
prospective inverse StrongTrans naturality-naturality field, proved without
assuming the identity or composition fields. -/
private theorem pointwiseInverseNaturalityIso_naturality
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a)
    {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (Q.map₂ η ▷ (e b).inv) ≫
        (pointwiseInverseNaturalityIso α e hom_eq g).hom =
      (pointwiseInverseNaturalityIso α e hom_eq f).hom ≫
        ((e a).inv ◁ P.map₂ η) := by
  let nf := pointwiseForwardNaturalityIso α e hom_eq f
  let ng := pointwiseForwardNaturalityIso α e hom_eq g
  let mf := pointwiseInverseNaturalityIso α e hom_eq f
  let mg := pointwiseInverseNaturalityIso α e hom_eq g
  let adjA := (e a).toAdjunction
  let adjB := (e b).toAdjunction
  let left := (e a).inv ◁ P.map₂ η
  let right := Q.map₂ η ▷ (e b).inv
  have hForward :
      (P.map₂ η ▷ (e b).hom) ≫ ng.hom =
        nf.hom ≫ ((e a).hom ◁ Q.map₂ η) := by
    exact pointwiseForwardNaturalityIso_naturality_of_app_eq α
      (fun x => (e x).hom) (funext hom_eq) η
  have hBridgeF :
      mf.inv = Bicategory.mateEquiv adjA adjB nf.hom :=
    pointwiseInverseNaturalityIso_inv α e hom_eq f
  have hBridgeG :
      mg.inv = Bicategory.mateEquiv adjA adjB ng.hom :=
    pointwiseInverseNaturalityIso_inv α e hom_eq g
  have hPre := Bicategory.mateEquiv_precomp
    adjA adjB (Q.map g) (P.map₂ η) ng.hom
  have hPost := Bicategory.mateEquiv_postcomp
    adjA adjB (P.map f) (Q.map₂ η) nf.hom
  have hMate := congrArg
    (Bicategory.mateEquiv adjA adjB) hForward
  have hInv : left ≫ mg.inv = mf.inv ≫ right := by
    calc
      _ = left ≫ Bicategory.mateEquiv adjA adjB ng.hom :=
        congrArg (fun z => left ≫ z) hBridgeG
      _ = Bicategory.mateEquiv adjA adjB
          ((P.map₂ η ▷ (e b).hom) ≫ ng.hom) := hPre.symm
      _ = Bicategory.mateEquiv adjA adjB
          (nf.hom ≫ ((e a).hom ◁ Q.map₂ η)) := hMate
      _ = Bicategory.mateEquiv adjA adjB nf.hom ≫ right := hPost
      _ = mf.inv ≫ right :=
        congrArg (fun z => z ≫ right) hBridgeF.symm
  have hCancel := congrArg (fun z => mf.hom ≫ z ≫ mg.hom) hInv
  change right ≫ mg.hom = mf.hom ≫ left
  simpa only [Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hCancel.symm

/-- Reindex the actual forward identity equation through a free family of
one-cells. Equality elimination changes only that family, never the supplied
pointwise equivalence records. -/
private theorem pointwiseForwardNaturalityIso_identity_of_app_eq
    (α : P ⟶ Q) (l : ∀ a, P.obj a ⟶ Q.obj a) (hl : l = α.app)
    (a : A) :
    let n :=
      eqToIso
          (congrArg (fun z => P.map (𝟙 a) ≫ z) (congrFun hl a)) ≪≫
        α.naturality (𝟙 a) ≪≫
        eqToIso
          (congrArg (fun z => z ≫ Q.map (𝟙 a)) (congrFun hl a)).symm
    n.hom ≫ (l a ◁ (Q.mapId a).hom) =
      ((P.mapId a).hom ▷ l a) ≫
        (λ_ (l a)).hom ≫ (ρ_ (l a)).inv := by
  subst l
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  exact α.naturality_id a

/-- The chosen inverse naturality squares satisfy the native identity law.
Both pseudofunctor identity caps are retained. The proof takes mates of the
actual forward identity law and uses the triangles of the supplied pointwise
adjoint equivalence. -/
private theorem pointwiseInverseNaturalityIso_naturality_id
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) (a : A) :
    (pointwiseInverseNaturalityIso α e hom_eq (𝟙 a)).hom ≫
        (e a).inv ◁ (P.mapId a).hom =
      ((Q.mapId a).hom ▷ (e a).inv) ≫
        (λ_ (e a).inv).hom ≫ (ρ_ (e a).inv).inv := by
  let E : P.obj a ≌ Q.obj a := e a
  let t : P.obj a ⟶ Q.obj a := E.hom
  let s : Q.obj a ⟶ P.obj a := E.inv
  let i : a ⟶ a := 𝟙 a
  let p : P.obj a ⟶ P.obj a := P.map i
  let q : Q.obj a ⟶ Q.obj a := Q.map i
  let k : p ≅ 𝟙 (P.obj a) := P.mapId a
  let l : q ≅ 𝟙 (Q.obj a) := Q.mapId a
  let N : p ≫ t ≅ t ≫ q :=
    pointwiseForwardNaturalityIso α e hom_eq i
  let M : q ≫ s ≅ s ≫ p :=
    pointwiseInverseNaturalityIso α e hom_eq i
  have hForward :
      N.hom ≫ t ◁ l.hom =
        (k.hom ▷ t) ≫ (λ_ t).hom ≫ (ρ_ t).inv := by
    exact pointwiseForwardNaturalityIso_identity_of_app_eq α
      (fun x => (e x).hom) (funext hom_eq) a
  have hNormalized :
      (((k.inv ▷ t) ≫ N.hom) ≫ (t ◁ l.hom)) =
        (λ_ t).hom ≫ (ρ_ t).inv := by
    calc
      _ = (k.inv ▷ t) ≫ (N.hom ≫ t ◁ l.hom) :=
        Category.assoc _ _ _
      _ = (k.inv ▷ t) ≫
          ((k.hom ▷ t) ≫ (λ_ t).hom ≫ (ρ_ t).inv) :=
        congrArg (fun z => (k.inv ▷ t) ≫ z) hForward
      _ = ((k.inv ▷ t) ≫ (k.hom ▷ t)) ≫
          ((λ_ t).hom ≫ (ρ_ t).inv) :=
        (Category.assoc _ _ _).symm
      _ = _ := by
        rw [Bicategory.inv_hom_whiskerRight]
        simp only [Category.id_comp]
  have hBridge := pointwiseInverseNaturalityIso_inv α e hom_eq i
  change M.inv = Bicategory.mateEquiv E.toAdjunction E.toAdjunction N.hom at hBridge
  have hPre :
      Bicategory.mateEquiv E.toAdjunction E.toAdjunction
          ((k.inv ▷ t) ≫ N.hom) =
        (s ◁ k.inv) ≫ M.inv :=
    (Bicategory.mateEquiv_precomp E.toAdjunction E.toAdjunction
      q k.inv N.hom).trans
      (congrArg (fun z => (s ◁ k.inv) ≫ z) hBridge.symm)
  have hPost :
      Bicategory.mateEquiv E.toAdjunction E.toAdjunction
          (((k.inv ▷ t) ≫ N.hom) ≫ (t ◁ l.hom)) =
        Bicategory.mateEquiv E.toAdjunction E.toAdjunction
            ((k.inv ▷ t) ≫ N.hom) ≫ (l.hom ▷ s) :=
    Bicategory.mateEquiv_postcomp E.toAdjunction E.toAdjunction
      (𝟙 (P.obj a)) l.hom ((k.inv ▷ t) ≫ N.hom)
  have hPrePost :
      Bicategory.mateEquiv E.toAdjunction E.toAdjunction
          (((k.inv ▷ t) ≫ N.hom) ≫ (t ◁ l.hom)) =
        ((s ◁ k.inv) ≫ M.inv) ≫ (l.hom ▷ s) :=
    hPost.trans
      (congrArg (fun z => z ≫ (l.hom ▷ s)) hPre)
  have hCanonical :
      Bicategory.mateEquiv E.toAdjunction E.toAdjunction
          ((λ_ t).hom ≫ (ρ_ t).inv) =
        (ρ_ s).hom ≫ (λ_ s).inv :=
    Bicategory.mateEquiv_leftUnitor_hom_rightUnitor_inv E.toAdjunction
  have hMate :
      ((s ◁ k.inv) ≫ M.inv) ≫ (l.hom ▷ s) =
        (ρ_ s).hom ≫ (λ_ s).inv :=
    hPrePost.symm.trans
      ((congrArg
        (Bicategory.mateEquiv E.toAdjunction E.toAdjunction)
        hNormalized).trans hCanonical)
  let J : s ≫ 𝟙 (P.obj a) ≅ 𝟙 (Q.obj a) ≫ s :=
    Bicategory.whiskerLeftIso s k.symm ≪≫ M.symm ≪≫
      Bicategory.whiskerRightIso l s
  have hJ : J = (ρ_ s) ≪≫ (λ_ s).symm := by
    apply Iso.ext
    simpa only [J, Iso.trans_hom, Iso.symm_hom,
      Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Category.assoc] using hMate
  have hInv :
      (l.inv ▷ s) ≫ M.hom ≫ (s ◁ k.hom) =
        (λ_ s).hom ≫ (ρ_ s).inv := by
    have h := congrArg Iso.inv hJ
    change ((l.inv ▷ s) ≫ M.hom) ≫ (s ◁ k.hom) =
      (λ_ s).hom ≫ (ρ_ s).inv at h
    exact (Category.assoc _ _ _).symm.trans h
  change M.hom ≫ (s ◁ k.hom) =
    (l.hom ▷ s) ≫ (λ_ s).hom ≫ (ρ_ s).inv
  rw [← cancel_epi (Bicategory.whiskerRightIso l s).inv]
  simpa only [Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Category.assoc, Bicategory.inv_hom_whiskerRight_assoc] using hInv

/-- Reindex the actual forward composition equation using a free family of
one-cells. Equality elimination changes only that family, not the pointwise
equivalence records later supplied by the caller. -/
private theorem forwardNaturality_comp_of_app_eq
    (α : P ⟶ Q) (l : ∀ a, P.obj a ⟶ Q.obj a) (hl : l = α.app)
    {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    let nf :=
      eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun hl b)) ≪≫
        α.naturality f ≪≫
        eqToIso (congrArg (fun z => z ≫ Q.map f) (congrFun hl a)).symm
    let ng :=
      eqToIso (congrArg (fun z => P.map g ≫ z) (congrFun hl c)) ≪≫
        α.naturality g ≪≫
        eqToIso (congrArg (fun z => z ≫ Q.map g) (congrFun hl b)).symm
    let nfg :=
      eqToIso (congrArg (fun z => P.map (f ≫ g) ≫ z) (congrFun hl c)) ≪≫
        α.naturality (f ≫ g) ≪≫
        eqToIso
          (congrArg (fun z => z ≫ Q.map (f ≫ g)) (congrFun hl a)).symm
    nfg.hom ≫ (l a ◁ (Q.mapComp f g).hom) =
      ((P.mapComp f g).hom ▷ l c) ≫
        Bicategory.leftAdjointSquare.vcomp nf.hom ng.hom := by
  subst l
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  have h := congrArg Iso.hom (α.naturalityCompIso f g)
  simp only [Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom] at h
  change
    (α.naturality (f ≫ g)).hom ≫ (α.app a ◁ (Q.mapComp f g).hom) =
      ((P.mapComp f g).hom ▷ α.app c) ≫
        Bicategory.leftAdjointSquare.vcomp
          (α.naturality f).hom (α.naturality g).hom at h
  exact h

/-- The actual composition equation for the chosen inverse components. The
forward transformation supplies its own composition law; no inverse
transformation or inverse composition field is an input. -/
private theorem pointwiseInverseNaturalityIso_naturality_comp
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a)
    {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (pointwiseInverseNaturalityIso α e hom_eq (f ≫ g)).hom ≫
        ((e a).inv ◁ (P.mapComp f g).hom) =
      ((Q.mapComp f g).hom ▷ (e c).inv) ≫
        (α_ (Q.map f) (Q.map g) (e c).inv).hom ≫
        (Q.map f ◁ (pointwiseInverseNaturalityIso α e hom_eq g).hom) ≫
        (α_ (Q.map f) (e b).inv (P.map g)).inv ≫
        ((pointwiseInverseNaturalityIso α e hom_eq f).hom ▷ P.map g) ≫
        (α_ (e a).inv (P.map f) (P.map g)).hom := by
  let la := (e a).hom
  let lc := (e c).hom
  let ra := (e a).inv
  let rb := (e b).inv
  let rc := (e c).inv
  let nf := pointwiseForwardNaturalityIso α e hom_eq f
  let ng := pointwiseForwardNaturalityIso α e hom_eq g
  let nfg := pointwiseForwardNaturalityIso α e hom_eq (f ≫ g)
  let Mf := pointwiseInverseNaturalityIso α e hom_eq f
  let Mg := pointwiseInverseNaturalityIso α e hom_eq g
  let Mfg := pointwiseInverseNaturalityIso α e hom_eq (f ≫ g)
  let pcap := P.mapComp f g
  let qcap := Q.mapComp f g
  let forwardHom : Type vB := P.obj a ⟶ Q.obj c
  let forwardCategory : Category.{wB} forwardHom := inferInstance
  let reverseHom : Type vB := Q.obj a ⟶ P.obj c
  let reverseCategory : Category.{wB} reverseHom := inferInstance
  have hForward :
      nfg.hom ≫ (la ◁ qcap.hom) =
        (pcap.hom ▷ lc) ≫
          Bicategory.leftAdjointSquare.vcomp nf.hom ng.hom := by
    exact forwardNaturality_comp_of_app_eq α
      (fun x => (e x).hom) (funext hom_eq) f g
  let square := Bicategory.leftAdjointSquare.vcomp nf.hom ng.hom
  let σ : (P.map f ≫ P.map g) ≫ lc ⟶ la ≫ (Q.map f ≫ Q.map g) :=
    ((pcap.inv ▷ lc) ≫ nfg.hom) ≫ (la ◁ qcap.hom)
  have hσ : σ = square := by
    let pInv := pcap.inv ▷ lc
    let pHom := pcap.hom ▷ lc
    let qHom := la ◁ qcap.hom
    have hFirst : σ = pInv ≫ (nfg.hom ≫ qHom) :=
      @Category.assoc forwardHom forwardCategory _ _ _ _
        pInv nfg.hom qHom
    have hForwardContext :
        pInv ≫ (nfg.hom ≫ qHom) = pInv ≫ (pHom ≫ square) :=
      congrArg (fun z => pInv ≫ z) hForward
    have hGroup : pInv ≫ (pHom ≫ square) = (pInv ≫ pHom) ≫ square :=
      (@Category.assoc forwardHom forwardCategory _ _ _ _
        pInv pHom square).symm
    have hPair : pInv ≫ pHom = 𝟙 ((P.map f ≫ P.map g) ≫ lc) :=
      Bicategory.inv_hom_whiskerRight pcap lc
    have hPairContext :
        (pInv ≫ pHom) ≫ square =
          𝟙 ((P.map f ≫ P.map g) ≫ lc) ≫ square :=
      congrArg
        (fun z : ((P.map f ≫ P.map g) ≫ lc) ⟶
            ((P.map f ≫ P.map g) ≫ lc) => z ≫ square)
        hPair
    have hId : 𝟙 ((P.map f ≫ P.map g) ≫ lc) ≫ square = square :=
      forwardCategory.id_comp square
    exact hFirst.trans
      (hForwardContext.trans (hGroup.trans (hPairContext.trans hId)))
  have hBridgeF :
      Mf.inv = Bicategory.mateEquiv (e a).toAdjunction (e b).toAdjunction nf.hom :=
    Bicategory.Equivalence.inverseNaturalityIso_inv_eq_mate
      (e a) (e b) (P.map f) (Q.map f) nf
  have hBridgeG :
      Mg.inv = Bicategory.mateEquiv (e b).toAdjunction (e c).toAdjunction ng.hom :=
    Bicategory.Equivalence.inverseNaturalityIso_inv_eq_mate
      (e b) (e c) (P.map g) (Q.map g) ng
  have hBridgeFG :
      Mfg.inv = Bicategory.mateEquiv (e a).toAdjunction (e c).toAdjunction nfg.hom :=
    Bicategory.Equivalence.inverseNaturalityIso_inv_eq_mate
      (e a) (e c) (P.map (f ≫ g)) (Q.map (f ≫ g)) nfg
  have hPre := Bicategory.mateEquiv_precomp
    (e a).toAdjunction (e c).toAdjunction (Q.map (f ≫ g)) pcap.inv nfg.hom
  have hPost := Bicategory.mateEquiv_postcomp
    (e a).toAdjunction (e c).toAdjunction (P.map f ≫ P.map g)
      qcap.hom ((pcap.inv ▷ lc) ≫ nfg.hom)
  have hPreChosen :
      Bicategory.mateEquiv (e a).toAdjunction (e c).toAdjunction
          ((pcap.inv ▷ lc) ≫ nfg.hom) =
        (ra ◁ pcap.inv) ≫ Mfg.inv :=
    hPre.trans
      (congrArg (fun z => (ra ◁ pcap.inv) ≫ z) hBridgeFG.symm)
  have hMateσ :
      Bicategory.mateEquiv (e a).toAdjunction (e c).toAdjunction σ =
        ((ra ◁ pcap.inv) ≫ Mfg.inv) ≫ (qcap.hom ▷ rc) :=
    hPost.trans
      (congrArg (fun z => z ≫ (qcap.hom ▷ rc)) hPreChosen)
  have hMateσSquare := congrArg
    (Bicategory.mateEquiv (e a).toAdjunction (e c).toAdjunction) hσ
  have hVcomp := Bicategory.mateEquiv_vcomp
    (e a).toAdjunction (e b).toAdjunction (e c).toAdjunction nf.hom ng.hom
  have hVcompF :
      Bicategory.rightAdjointSquare.vcomp
          (Bicategory.mateEquiv (e a).toAdjunction (e b).toAdjunction nf.hom)
          (Bicategory.mateEquiv (e b).toAdjunction (e c).toAdjunction ng.hom) =
        Bicategory.rightAdjointSquare.vcomp Mf.inv
          (Bicategory.mateEquiv (e b).toAdjunction (e c).toAdjunction ng.hom) :=
    congrArg
      (fun z => Bicategory.rightAdjointSquare.vcomp z
        (Bicategory.mateEquiv (e b).toAdjunction (e c).toAdjunction ng.hom))
      hBridgeF.symm
  have hVcompG :
      Bicategory.rightAdjointSquare.vcomp Mf.inv
          (Bicategory.mateEquiv (e b).toAdjunction (e c).toAdjunction ng.hom) =
        Bicategory.rightAdjointSquare.vcomp Mf.inv Mg.inv :=
    congrArg (fun z => Bicategory.rightAdjointSquare.vcomp Mf.inv z) hBridgeG.symm
  have hMateWord :
      ((ra ◁ pcap.inv) ≫ Mfg.inv) ≫ (qcap.hom ▷ rc) =
        Bicategory.rightAdjointSquare.vcomp Mf.inv Mg.inv :=
    hMateσ.symm.trans
      (hMateσSquare.trans (hVcomp.trans (hVcompF.trans hVcompG)))
  let T : @Iso reverseHom reverseCategory
      ((Q.map f ≫ Q.map g) ≫ rc) (ra ≫ (P.map f ≫ P.map g)) :=
    α_ (Q.map f) (Q.map g) rc ≪≫
      (whiskerLeftIso (Q.map f) Mg ≪≫
        ((α_ (Q.map f) rb (P.map g)).symm ≪≫
          (whiskerRightIso Mf (P.map g) ≪≫ α_ ra (P.map f) (P.map g))))
  let t₀ := (α_ ra (P.map f) (P.map g)).inv
  let t₁ := Mf.inv ▷ P.map g
  let t₂ := (α_ (Q.map f) rb (P.map g)).hom
  let t₃ := Q.map f ◁ Mg.inv
  let t₄ := (α_ (Q.map f) (Q.map g) rc).inv
  have hTInvRaw : T.inv = (((t₀ ≫ t₁) ≫ t₂) ≫ t₃) ≫ t₄ := rfl
  have hTInvAssoc₀ :
      (((t₀ ≫ t₁) ≫ t₂) ≫ t₃) ≫ t₄ =
        ((t₀ ≫ t₁) ≫ t₂) ≫ (t₃ ≫ t₄) :=
    @Category.assoc reverseHom reverseCategory _ _ _ _
      ((t₀ ≫ t₁) ≫ t₂) t₃ t₄
  have hTInvAssoc₁ :
      ((t₀ ≫ t₁) ≫ t₂) ≫ (t₃ ≫ t₄) =
        (t₀ ≫ t₁) ≫ (t₂ ≫ (t₃ ≫ t₄)) :=
    @Category.assoc reverseHom reverseCategory _ _ _ _
      (t₀ ≫ t₁) t₂ (t₃ ≫ t₄)
  have hTInvAssoc₂ :
      (t₀ ≫ t₁) ≫ (t₂ ≫ (t₃ ≫ t₄)) =
        t₀ ≫ (t₁ ≫ (t₂ ≫ (t₃ ≫ t₄))) :=
    @Category.assoc reverseHom reverseCategory _ _ _ _
      t₀ t₁ (t₂ ≫ (t₃ ≫ t₄))
  have hTInvLiteral :
      t₀ ≫ (t₁ ≫ (t₂ ≫ (t₃ ≫ t₄))) =
        Bicategory.rightAdjointSquare.vcomp Mf.inv Mg.inv := rfl
  have hTInv : T.inv = Bicategory.rightAdjointSquare.vcomp Mf.inv Mg.inv :=
    hTInvRaw.trans
      (hTInvAssoc₀.trans
        (hTInvAssoc₁.trans (hTInvAssoc₂.trans hTInvLiteral)))
  let cap : @Iso reverseHom reverseCategory
      (Q.map (f ≫ g) ≫ rc) ((Q.map f ≫ Q.map g) ≫ rc) :=
    whiskerRightIso qcap rc
  let lhsIso : @Iso reverseHom reverseCategory
      (Q.map (f ≫ g) ≫ rc) (ra ≫ (P.map f ≫ P.map g)) :=
    Mfg ≪≫ whiskerLeftIso ra pcap
  let rhsIso : @Iso reverseHom reverseCategory
      (Q.map (f ≫ g) ≫ rc) (ra ≫ (P.map f ≫ P.map g)) :=
    cap ≪≫ T
  have hLInv : lhsIso.inv = (ra ◁ pcap.inv) ≫ Mfg.inv := rfl
  have hLInvContext :
      lhsIso.inv ≫ cap.hom =
        ((ra ◁ pcap.inv) ≫ Mfg.inv) ≫ cap.hom :=
    congrArg (fun z => z ≫ cap.hom) hLInv
  have hInverseSquare : lhsIso.inv ≫ cap.hom = T.inv :=
    hLInvContext.trans (hMateWord.trans hTInv.symm)
  have hCancel : lhsIso.inv = T.inv ≫ cap.inv :=
    (Iso.eq_comp_inv cap).mpr hInverseSquare
  have hRInv : rhsIso.inv = T.inv ≫ cap.inv := rfl
  have hIsos : lhsIso = rhsIso := Iso.ext_inv (hCancel.trans hRInv.symm)
  have hHoms := congrArg
    (fun z : @Iso reverseHom reverseCategory
      (Q.map (f ≫ g) ≫ rc) (ra ≫ (P.map f ≫ P.map g)) => z.hom)
    hIsos
  change
    Mfg.hom ≫ (ra ◁ pcap.hom) =
      (qcap.hom ▷ rc) ≫ (α_ (Q.map f) (Q.map g) rc).hom ≫
        (Q.map f ◁ Mg.hom) ≫ (α_ (Q.map f) rb (P.map g)).inv ≫
        (Mf.hom ▷ P.map g) ≫ (α_ ra (P.map f) (P.map g)).hom at hHoms
  exact hHoms

/-- The strong transformation whose components and naturality isomorphisms are
the chosen pointwise inverses of those of α. -/
def pointwiseInverse
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) : Q ⟶ P where
  app a := (e a).inv
  naturality f := pointwiseInverseNaturalityIso α e hom_eq f
  naturality_naturality η := by
    exact pointwiseInverseNaturalityIso_naturality (A := A) (B := B) (P := P) (Q := Q)
      α e hom_eq η
  naturality_id a := by
    exact pointwiseInverseNaturalityIso_naturality_id (A := A) (B := B) (P := P) (Q := Q)
      α e hom_eq a
  naturality_comp f g := by
    exact pointwiseInverseNaturalityIso_naturality_comp (A := A) (B := B) (P := P) (Q := Q)
      α e hom_eq f g

@[simp]
theorem pointwiseInverse_app
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) (a : A) :
    (pointwiseInverse α e hom_eq).app a = (e a).inv := rfl

@[simp]
theorem pointwiseInverse_naturality
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a)
    {a b : A} (f : a ⟶ b) :
    (pointwiseInverse α e hom_eq).naturality f =
      pointwiseInverseNaturalityIso α e hom_eq f := rfl

/-- The actual pointwise unit, transported only along the specified equality
between the supplied equivalence hom and the forward component. -/
def pointwiseInverseUnitAppIso
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) (a : A) :
    𝟙 (P.obj a) ≅ α.app a ≫ (e a).inv :=
  (e a).unit ≪≫
    eqToIso (congrArg (fun z => z ≫ (e a).inv) (hom_eq a))

/-- Free-family form of the unit square. The raw forward square has literal
`l` endpoints, while `n` transports it to the actual pointwise-equivalence
forward cells before taking its chosen inverse mate. -/
private theorem pointwiseInverseUnitSquare_of_family
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (l : ∀ a, P.obj a ⟶ Q.obj a)
    (he : (fun x => (e x).hom) = l) (hl : l = α.app)
    {a b : A} (f : a ⟶ b) :
    let raw :=
      eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun hl b)) ≪≫
        α.naturality f ≪≫
        eqToIso
          (congrArg (fun z => z ≫ Q.map f) (congrFun hl a)).symm
    let n :=
      eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun he b)) ≪≫
        raw ≪≫
        eqToIso
          (congrArg (fun z => z ≫ Q.map f) (congrFun he a)).symm
    let m := Bicategory.SpecifiedEquivalence.inverseNaturalityIso
      (e a).toSpecified (e b).toSpecified (P.map f) (Q.map f) n
    let ua := (e a).unit ≪≫
      eqToIso (congrArg (fun z => z ≫ (e a).inv) (congrFun he a))
    let ub := (e b).unit ≪≫
      eqToIso (congrArg (fun z => z ≫ (e b).inv) (congrFun he b))
    P.map f ◁ ub.hom ≫
        (α_ (P.map f) (l b) (e b).inv).inv ≫
        (raw.hom ▷ (e b).inv) ≫
        (α_ (l a) (Q.map f) (e b).inv).hom ≫
        (l a ◁ m.hom) ≫
        (α_ (l a) (e a).inv (P.map f)).inv =
      (ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv ≫
        (ua.hom ▷ P.map f) := by
  cases he
  let raw :=
    eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun hl b)) ≪≫
      α.naturality f ≪≫
      eqToIso
        (congrArg (fun z => z ≫ Q.map f) (congrFun hl a)).symm
  let n :=
    eqToIso
        (congrArg (fun z => P.map f ≫ z)
          (congrFun (rfl : (fun x => (e x).hom) = fun x => (e x).hom) b)) ≪≫
      raw ≪≫
      eqToIso
        (congrArg (fun z => z ≫ Q.map f)
          (congrFun (rfl : (fun x => (e x).hom) = fun x => (e x).hom) a)).symm
  let m := Bicategory.SpecifiedEquivalence.inverseNaturalityIso
    (e a).toSpecified (e b).toSpecified (P.map f) (Q.map f) n
  let ua := (e a).unit ≪≫
    eqToIso
      (congrArg (fun z => z ≫ (e a).inv)
        (congrFun (rfl : (fun x => (e x).hom) = fun x => (e x).hom) a))
  let ub := (e b).unit ≪≫
    eqToIso
      (congrArg (fun z => z ≫ (e b).inv)
        (congrFun (rfl : (fun x => (e x).hom) = fun x => (e x).hom) b))
  let forwardHom : Type vB := P.obj a ⟶ Q.obj b
  let forwardCategory : Category.{wB} forwardHom := inferInstance
  let unitAHom : Type vB := P.obj a ⟶ P.obj a
  let unitACategory : Category.{wB} unitAHom := inferInstance
  let unitBHom : Type vB := P.obj b ⟶ P.obj b
  let unitBCategory : Category.{wB} unitBHom := inferInstance
  have hN : n.hom = raw.hom := by
    have hIso : n = raw := by
      dsimp only [n]
      simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
    exact congrArg Iso.hom hIso
  have hUa : ua.hom = (e a).unit.hom := by
    have hIso : ua = (e a).unit := by
      dsimp only [ua]
      simp only [eqToIso_refl, Iso.trans_refl]
    exact congrArg Iso.hom hIso
  have hUb : ub.hom = (e b).unit.hom := by
    have hIso : ub = (e b).unit := by
      dsimp only [ub]
      simp only [eqToIso_refl, Iso.trans_refl]
    exact congrArg Iso.hom hIso
  have hBridge :
      Bicategory.mateEquiv (e a).toAdjunction (e b).toAdjunction n.hom =
        m.inv :=
    (Bicategory.Equivalence.inverseNaturalityIso_inv_eq_mate
      (e a) (e b) (P.map f) (Q.map f) n).symm
  have hNative := Bicategory.unitSquare_of_mateEquiv_eq_inv
    (e a).toAdjunction (e b).toAdjunction n.hom m hBridge
  rw [Bicategory.Equivalence.toAdjunction_unit] at hNative
  have hUbW :
      P.map f ◁ ub.hom = P.map f ◁ (e b).unit.hom :=
    congrArg (fun z => P.map f ◁ z) hUb
  have hNW :
      raw.hom ▷ (e b).inv = n.hom ▷ (e b).inv :=
    congrArg (fun z => z ▷ (e b).inv) hN.symm
  have hUaW :
      (e a).unit.hom ▷ P.map f = ua.hom ▷ P.map f :=
    congrArg (fun z => z ▷ P.map f) hUa.symm
  have hUbContext :
      (P.map f ◁ ub.hom) ≫
          (α_ (P.map f) (e b).hom (e b).inv).inv ≫
          (raw.hom ▷ (e b).inv) ≫
          (α_ (e a).hom (Q.map f) (e b).inv).hom ≫
          ((e a).hom ◁ m.hom) ≫
          (α_ (e a).hom (e a).inv (P.map f)).inv =
        (P.map f ◁ (e b).unit.hom) ≫
          (α_ (P.map f) (e b).hom (e b).inv).inv ≫
          (raw.hom ▷ (e b).inv) ≫
          (α_ (e a).hom (Q.map f) (e b).inv).hom ≫
          ((e a).hom ◁ m.hom) ≫
          (α_ (e a).hom (e a).inv (P.map f)).inv :=
    congrArg
      (fun z =>
        z ≫ (α_ (P.map f) (e b).hom (e b).inv).inv ≫
          (raw.hom ▷ (e b).inv) ≫
          (α_ (e a).hom (Q.map f) (e b).inv).hom ≫
          ((e a).hom ◁ m.hom) ≫
          (α_ (e a).hom (e a).inv (P.map f)).inv)
      hUbW
  have hNContext :
      (P.map f ◁ (e b).unit.hom) ≫
          (α_ (P.map f) (e b).hom (e b).inv).inv ≫
          (raw.hom ▷ (e b).inv) ≫
          (α_ (e a).hom (Q.map f) (e b).inv).hom ≫
          ((e a).hom ◁ m.hom) ≫
          (α_ (e a).hom (e a).inv (P.map f)).inv =
        (P.map f ◁ (e b).unit.hom) ≫
          (α_ (P.map f) (e b).hom (e b).inv).inv ≫
          (n.hom ▷ (e b).inv) ≫
          (α_ (e a).hom (Q.map f) (e b).inv).hom ≫
          ((e a).hom ◁ m.hom) ≫
          (α_ (e a).hom (e a).inv (P.map f)).inv :=
    congrArg
      (fun z =>
        (P.map f ◁ (e b).unit.hom) ≫
          (α_ (P.map f) (e b).hom (e b).inv).inv ≫ z ≫
          (α_ (e a).hom (Q.map f) (e b).inv).hom ≫
          ((e a).hom ◁ m.hom) ≫
          (α_ (e a).hom (e a).inv (P.map f)).inv)
      hNW
  have hLeft := hUbContext.trans hNContext
  have hRight :
      (ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv ≫
          ((e a).unit.hom ▷ P.map f) =
        (ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv ≫
          (ua.hom ▷ P.map f) :=
    congrArg
      (fun z => (ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv ≫ z)
      hUaW
  change
    (P.map f ◁ ub.hom) ≫
        (α_ (P.map f) (e b).hom (e b).inv).inv ≫
        (raw.hom ▷ (e b).inv) ≫
        (α_ (e a).hom (Q.map f) (e b).inv).hom ≫
        ((e a).hom ◁ m.hom) ≫
        (α_ (e a).hom (e a).inv (P.map f)).inv =
      (ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv ≫
        (ua.hom ▷ P.map f)
  exact hLeft.trans (hNative.trans hRight)

/-- The exact native unit-modification square for the actual forward
StrongTrans component and the mate-defined pointwise inverse naturality. -/
private theorem pointwiseInverseUnitSquare
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a)
    {a b : A} (f : a ⟶ b) :
    let m := pointwiseInverseNaturalityIso α e hom_eq f
    let ua := pointwiseInverseUnitAppIso α e hom_eq a
    let ub := pointwiseInverseUnitAppIso α e hom_eq b
    P.map f ◁ ub.hom ≫
        (α_ (P.map f) (α.app b) (e b).inv).inv ≫
        ((α.naturality f).hom ▷ (e b).inv) ≫
        (α_ (α.app a) (Q.map f) (e b).inv).hom ≫
        (α.app a ◁ m.hom) ≫
        (α_ (α.app a) (e a).inv (P.map f)).inv =
      (ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv ≫
        (ua.hom ▷ P.map f) := by
  let he : (fun x => (e x).hom) = α.app := funext hom_eq
  let rawH :=
    eqToIso
        (congrArg (fun z => P.map f ≫ z)
          (congrFun (rfl : α.app = α.app) b)) ≪≫
      α.naturality f ≪≫
      eqToIso
        (congrArg (fun z => z ≫ Q.map f)
          (congrFun (rfl : α.app = α.app) a)).symm
  let nH :=
    eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun he b)) ≪≫
      rawH ≪≫
      eqToIso
        (congrArg (fun z => z ≫ Q.map f) (congrFun he a)).symm
  let mH := Bicategory.SpecifiedEquivalence.inverseNaturalityIso
    (e a).toSpecified (e b).toSpecified (P.map f) (Q.map f) nH
  let uaH := (e a).unit ≪≫
    eqToIso (congrArg (fun z => z ≫ (e a).inv) (congrFun he a))
  let ubH := (e b).unit ≪≫
    eqToIso (congrArg (fun z => z ≫ (e b).inv) (congrFun he b))
  let nP := pointwiseForwardNaturalityIso α e hom_eq f
  let mP := pointwiseInverseNaturalityIso α e hom_eq f
  let uaP := pointwiseInverseUnitAppIso α e hom_eq a
  let ubP := pointwiseInverseUnitAppIso α e hom_eq b
  have hAppA : congrFun he a = hom_eq a := Subsingleton.elim _ _
  have hAppB : congrFun he b = hom_eq b := Subsingleton.elim _ _
  have hRaw : rawH = α.naturality f := by
    dsimp only [rawH]
    simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  have hN : nH = nP := by
    dsimp only [nH, nP, pointwiseForwardNaturalityIso]
    rw [hAppA, hAppB, hRaw]
  have hM : mH = mP :=
    congrArg
      (fun z =>
        Bicategory.SpecifiedEquivalence.inverseNaturalityIso
          (e a).toSpecified (e b).toSpecified (P.map f) (Q.map f) z)
      hN
  have hUa : uaH = uaP := by
    dsimp only [uaH, uaP, pointwiseInverseUnitAppIso]
  have hUb : ubH = ubP := by
    dsimp only [ubH, ubP, pointwiseInverseUnitAppIso]
  have hRawHom : rawH.hom = (α.naturality f).hom :=
    congrArg Iso.hom hRaw
  have hMHom : mH.hom = mP.hom := congrArg Iso.hom hM
  have hUaHom : uaH.hom = uaP.hom := congrArg Iso.hom hUa
  have hUbHom : ubH.hom = ubP.hom := congrArg Iso.hom hUb
  have hHelper :=
    pointwiseInverseUnitSquare_of_family α e α.app he rfl f
  let helperLeft :=
    (P.map f ◁ ubH.hom) ≫
      (α_ (P.map f) (α.app b) (e b).inv).inv ≫
      (rawH.hom ▷ (e b).inv) ≫
      (α_ (α.app a) (Q.map f) (e b).inv).hom ≫
      (α.app a ◁ mH.hom) ≫
      (α_ (α.app a) (e a).inv (P.map f)).inv
  let leftUb :=
    (P.map f ◁ ubP.hom) ≫
      (α_ (P.map f) (α.app b) (e b).inv).inv ≫
      (rawH.hom ▷ (e b).inv) ≫
      (α_ (α.app a) (Q.map f) (e b).inv).hom ≫
      (α.app a ◁ mH.hom) ≫
      (α_ (α.app a) (e a).inv (P.map f)).inv
  let leftRaw :=
    (P.map f ◁ ubP.hom) ≫
      (α_ (P.map f) (α.app b) (e b).inv).inv ≫
      ((α.naturality f).hom ▷ (e b).inv) ≫
      (α_ (α.app a) (Q.map f) (e b).inv).hom ≫
      (α.app a ◁ mH.hom) ≫
      (α_ (α.app a) (e a).inv (P.map f)).inv
  let publicLeft :=
    (P.map f ◁ ubP.hom) ≫
      (α_ (P.map f) (α.app b) (e b).inv).inv ≫
      ((α.naturality f).hom ▷ (e b).inv) ≫
      (α_ (α.app a) (Q.map f) (e b).inv).hom ≫
      (α.app a ◁ mP.hom) ≫
      (α_ (α.app a) (e a).inv (P.map f)).inv
  let helperRight :=
    (ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv ≫
      (uaH.hom ▷ P.map f)
  let publicRight :=
    (ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv ≫
      (uaP.hom ▷ P.map f)
  change helperLeft = helperRight at hHelper
  have hUbW :
      P.map f ◁ ubH.hom = P.map f ◁ ubP.hom :=
    congrArg (fun z => P.map f ◁ z) hUbHom
  have hRawW :
      rawH.hom ▷ (e b).inv =
        (α.naturality f).hom ▷ (e b).inv :=
    congrArg (fun z => z ▷ (e b).inv) hRawHom
  have hMW :
      α.app a ◁ mH.hom = α.app a ◁ mP.hom :=
    congrArg (fun z => α.app a ◁ z) hMHom
  have hUaW :
      uaH.hom ▷ P.map f = uaP.hom ▷ P.map f :=
    congrArg (fun z => z ▷ P.map f) hUaHom
  have hUbContext : helperLeft = leftUb :=
    congrArg
      (fun z =>
        z ≫ (α_ (P.map f) (α.app b) (e b).inv).inv ≫
          (rawH.hom ▷ (e b).inv) ≫
          (α_ (α.app a) (Q.map f) (e b).inv).hom ≫
          (α.app a ◁ mH.hom) ≫
          (α_ (α.app a) (e a).inv (P.map f)).inv)
      hUbW
  have hRawContext : leftUb = leftRaw :=
    congrArg
      (fun z =>
        (P.map f ◁ ubP.hom) ≫
          (α_ (P.map f) (α.app b) (e b).inv).inv ≫ z ≫
          (α_ (α.app a) (Q.map f) (e b).inv).hom ≫
          (α.app a ◁ mH.hom) ≫
          (α_ (α.app a) (e a).inv (P.map f)).inv)
      hRawW
  have hMContext : leftRaw = publicLeft :=
    congrArg
      (fun z =>
        (P.map f ◁ ubP.hom) ≫
          (α_ (P.map f) (α.app b) (e b).inv).inv ≫
          ((α.naturality f).hom ▷ (e b).inv) ≫
          (α_ (α.app a) (Q.map f) (e b).inv).hom ≫ z ≫
          (α_ (α.app a) (e a).inv (P.map f)).inv)
      hMW
  have hLeft : helperLeft = publicLeft :=
    hUbContext.trans (hRawContext.trans hMContext)
  have hRight : helperRight = publicRight :=
    congrArg
      (fun z => (ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv ≫ z)
      hUaW
  change publicLeft = publicRight
  exact hLeft.symm.trans (hHelper.trans hRight)

/-- The original pointwise units assemble into the unit modification from the
identity of P to the forward transformation followed by its chosen inverse. -/
def pointwiseInverseUnitModIso
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) :
    𝟙 P ≅ α ≫ pointwiseInverse α e hom_eq :=
  StrongTrans.isoMk
    (fun a => pointwiseInverseUnitAppIso α e hom_eq a)
    (by
      intro a b f
      simp only [StrongTrans.categoryStruct_comp_naturality_hom,
        StrongTrans.categoryStruct_id_naturality_hom, pointwiseInverse_app,
        pointwiseInverse_naturality]
      have hSquare := pointwiseInverseUnitSquare
        (A := A) (B := B) (P := P) (Q := Q) α e hom_eq f
      let targetHom : Type vB := P.obj a ⟶ P.obj b
      let targetCategory : Category.{wB} targetHom := inferInstance
      have hAssoc :
          (ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv ≫
              ((pointwiseInverseUnitAppIso α e hom_eq a).hom ▷ P.map f) =
            ((ρ_ (P.map f)).hom ≫ (λ_ (P.map f)).inv) ≫
              ((pointwiseInverseUnitAppIso α e hom_eq a).hom ▷ P.map f) :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          (ρ_ (P.map f)).hom (λ_ (P.map f)).inv
          ((pointwiseInverseUnitAppIso α e hom_eq a).hom ▷ P.map f)).symm
      exact hSquare.trans hAssoc)

@[simp]
theorem pointwiseInverseUnitModIso_hom_app
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) (a : A) :
    (pointwiseInverseUnitModIso α e hom_eq).hom.as.app a =
      (pointwiseInverseUnitAppIso α e hom_eq a).hom :=
  rfl

@[simp]
theorem pointwiseInverseUnitModIso_inv_app
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) (a : A) :
    (pointwiseInverseUnitModIso α e hom_eq).inv.as.app a =
      (pointwiseInverseUnitAppIso α e hom_eq a).inv :=
  rfl

/-- The actual pointwise counit, transported only along the specified equality
between the supplied equivalence hom and the forward component. -/
def pointwiseInverseCounitAppIso
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) (a : A) :
    (e a).inv ≫ α.app a ≅ 𝟙 (Q.obj a) :=
  eqToIso
      (congrArg (fun z => (e a).inv ≫ z) (hom_eq a)).symm ≪≫
    (e a).counit

/-- Free-family form of the counit square. The raw forward square has literal
`l` endpoints and is separately transported to the actual pointwise
equivalence homs before its inverse mate is formed. -/
private theorem pointwiseInverseCounitSquare_of_family
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (l : ∀ a, P.obj a ⟶ Q.obj a)
    (he : (fun x => (e x).hom) = l) (hl : l = α.app)
    {a b : A} (f : a ⟶ b) :
    let raw :=
      eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun hl b)) ≪≫
        α.naturality f ≪≫
        eqToIso
          (congrArg (fun z => z ≫ Q.map f) (congrFun hl a)).symm
    let n :=
      eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun he b)) ≪≫
        raw ≪≫
        eqToIso
          (congrArg (fun z => z ≫ Q.map f) (congrFun he a)).symm
    let m := Bicategory.SpecifiedEquivalence.inverseNaturalityIso
      (e a).toSpecified (e b).toSpecified (P.map f) (Q.map f) n
    let ca := eqToIso
        (congrArg (fun z => (e a).inv ≫ z) (congrFun he a)).symm ≪≫
      (e a).counit
    let cb := eqToIso
        (congrArg (fun z => (e b).inv ≫ z) (congrFun he b)).symm ≪≫
      (e b).counit
    Q.map f ◁ cb.hom ≫
        (ρ_ (Q.map f)).hom ≫ (λ_ (Q.map f)).inv =
      (α_ (Q.map f) (e b).inv (l b)).inv ≫
        (m.hom ▷ l b) ≫
        (α_ (e a).inv (P.map f) (l b)).hom ≫
        ((e a).inv ◁ raw.hom) ≫
        (α_ (e a).inv (l a) (Q.map f)).inv ≫
        (ca.hom ▷ Q.map f) := by
  cases he
  let raw :=
    eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun hl b)) ≪≫
      α.naturality f ≪≫
      eqToIso
        (congrArg (fun z => z ≫ Q.map f) (congrFun hl a)).symm
  let n :=
    eqToIso
        (congrArg (fun z => P.map f ≫ z)
          (congrFun (rfl : (fun x => (e x).hom) = fun x => (e x).hom) b)) ≪≫
      raw ≪≫
      eqToIso
        (congrArg (fun z => z ≫ Q.map f)
          (congrFun (rfl : (fun x => (e x).hom) = fun x => (e x).hom) a)).symm
  let m := Bicategory.SpecifiedEquivalence.inverseNaturalityIso
    (e a).toSpecified (e b).toSpecified (P.map f) (Q.map f) n
  let ca := eqToIso
      (congrArg (fun z => (e a).inv ≫ z)
        (congrFun (rfl : (fun x => (e x).hom) = fun x => (e x).hom) a)).symm ≪≫
    (e a).counit
  let cb := eqToIso
      (congrArg (fun z => (e b).inv ≫ z)
        (congrFun (rfl : (fun x => (e x).hom) = fun x => (e x).hom) b)).symm ≪≫
    (e b).counit
  let counitWordHom : Type vB := Q.obj a ⟶ Q.obj b
  let counitWordCategory : Category.{wB} counitWordHom := inferInstance
  have hN : n.hom = raw.hom := by
    have hIso : n = raw := by
      dsimp only [n]
      simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
    exact congrArg Iso.hom hIso
  have hCa : ca.hom = (e a).counit.hom := by
    have hIso : ca = (e a).counit := by
      dsimp only [ca]
      simp only [eqToIso_refl, Iso.refl_trans]
    exact congrArg Iso.hom hIso
  have hCb : cb.hom = (e b).counit.hom := by
    have hIso : cb = (e b).counit := by
      dsimp only [cb]
      simp only [eqToIso_refl, Iso.refl_trans]
    exact congrArg Iso.hom hIso
  have hBridge :
      Bicategory.mateEquiv (e a).toAdjunction (e b).toAdjunction n.hom =
        m.inv :=
    (Bicategory.Equivalence.inverseNaturalityIso_inv_eq_mate
      (e a) (e b) (P.map f) (Q.map f) n).symm
  have hNative := Bicategory.counitSquare_of_mateEquiv_eq_inv
    (e a).toAdjunction (e b).toAdjunction n.hom m hBridge
  rw [Bicategory.Equivalence.toAdjunction_counit] at hNative
  let lead := α_ (Q.map f) (e b).inv (e b).hom
  let tail := λ_ (Q.map f)
  let leftFactor := Q.map f ◁ (e b).counit.hom
  let leftCore := leftFactor ≫ (ρ_ (Q.map f)).hom
  let leftFinal := leftFactor ≫ (ρ_ (Q.map f)).hom ≫ tail.inv
  let r₁ := m.hom ▷ (e b).hom
  let r₂ := (α_ (e a).inv (P.map f) (e b).hom).hom
  let r₃ := (e a).inv ◁ n.hom
  let r₄ := (α_ (e a).inv (e a).hom (Q.map f)).inv
  let r₅ := (e a).counit.hom ▷ Q.map f
  let s₅ := r₅ ≫ tail.hom
  let s₄ := r₄ ≫ s₅
  let s₃ := r₃ ≫ s₄
  let s₂ := r₂ ≫ s₃
  let rightCore := r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ r₅
  change lead.hom ≫ leftCore = r₁ ≫ s₂ at hNative
  have hAppend := congrArg (fun z => z ≫ tail.inv) hNative
  have hAppendLeft :
      (lead.hom ≫ leftCore) ≫ tail.inv =
        lead.hom ≫ leftFinal := by
    calc
      (lead.hom ≫ leftCore) ≫ tail.inv =
          lead.hom ≫ (leftCore ≫ tail.inv) :=
        counitWordCategory.assoc lead.hom leftCore tail.inv
      _ = lead.hom ≫ leftFinal :=
        congrArg (fun z => lead.hom ≫ z)
          (by
            dsimp only [leftCore, leftFinal, leftFactor]
            exact counitWordCategory.assoc
              (Q.map f ◁ (e b).counit.hom)
              (ρ_ (Q.map f)).hom tail.inv)
  have hCancel₅ : s₅ ≫ tail.inv = r₅ := by
    calc
      (r₅ ≫ tail.hom) ≫ tail.inv =
          r₅ ≫ (tail.hom ≫ tail.inv) :=
        counitWordCategory.assoc r₅ tail.hom tail.inv
      _ = r₅ ≫ 𝟙 _ :=
        congrArg (fun z => r₅ ≫ z) tail.hom_inv_id
      _ = r₅ := counitWordCategory.comp_id r₅
  have hCancel₄ : s₄ ≫ tail.inv = r₄ ≫ r₅ := by
    calc
      (r₄ ≫ s₅) ≫ tail.inv = r₄ ≫ (s₅ ≫ tail.inv) :=
        counitWordCategory.assoc r₄ s₅ tail.inv
      _ = r₄ ≫ r₅ := congrArg (fun z => r₄ ≫ z) hCancel₅
  have hCancel₃ :
      s₃ ≫ tail.inv = r₃ ≫ r₄ ≫ r₅ := by
    calc
      (r₃ ≫ s₄) ≫ tail.inv = r₃ ≫ (s₄ ≫ tail.inv) :=
        counitWordCategory.assoc r₃ s₄ tail.inv
      _ = r₃ ≫ r₄ ≫ r₅ :=
        congrArg (fun z => r₃ ≫ z) hCancel₄
  have hCancel₂ :
      s₂ ≫ tail.inv = r₂ ≫ r₃ ≫ r₄ ≫ r₅ := by
    calc
      (r₂ ≫ s₃) ≫ tail.inv = r₂ ≫ (s₃ ≫ tail.inv) :=
        counitWordCategory.assoc r₂ s₃ tail.inv
      _ = r₂ ≫ r₃ ≫ r₄ ≫ r₅ :=
        congrArg (fun z => r₂ ≫ z) hCancel₃
  have hAppendRight :
      (r₁ ≫ s₂) ≫ tail.inv = rightCore := by
    calc
      (r₁ ≫ s₂) ≫ tail.inv = r₁ ≫ (s₂ ≫ tail.inv) :=
        counitWordCategory.assoc r₁ s₂ tail.inv
      _ = r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ r₅ :=
        congrArg (fun z => r₁ ≫ z) hCancel₂
  have hCore : lead.hom ≫ leftFinal = rightCore :=
    hAppendLeft.symm.trans (hAppend.trans hAppendRight)
  have hMoved : leftFinal = lead.inv ≫ rightCore :=
    (Iso.eq_inv_comp lead).mpr hCore
  have hCbW :
      Q.map f ◁ cb.hom = Q.map f ◁ (e b).counit.hom :=
    congrArg (fun z => Q.map f ◁ z) hCb
  have hNW :
      (e a).inv ◁ n.hom = (e a).inv ◁ raw.hom :=
    congrArg (fun z => (e a).inv ◁ z) hN
  have hCaW :
      (e a).counit.hom ▷ Q.map f = ca.hom ▷ Q.map f :=
    congrArg (fun z => z ▷ Q.map f) hCa.symm
  let leftGoal :=
    (Q.map f ◁ cb.hom) ≫ (ρ_ (Q.map f)).hom ≫ tail.inv
  have hLeftTransport : leftGoal = leftFinal :=
    congrArg
      (fun z => z ≫ (ρ_ (Q.map f)).hom ≫ tail.inv)
      hCbW
  let r₃Raw := (e a).inv ◁ raw.hom
  let r₅Goal := ca.hom ▷ Q.map f
  let rightRaw := r₁ ≫ r₂ ≫ r₃Raw ≫ r₄ ≫ r₅
  let rightGoal := r₁ ≫ r₂ ≫ r₃Raw ≫ r₄ ≫ r₅Goal
  have hNCore : rightCore = rightRaw :=
    congrArg
      (fun z => r₁ ≫ r₂ ≫ z ≫ r₄ ≫ r₅)
      hNW
  have hCaCore : rightRaw = rightGoal :=
    congrArg
      (fun z => r₁ ≫ r₂ ≫ r₃Raw ≫ r₄ ≫ z)
      hCaW
  have hRightTransport :
      lead.inv ≫ rightCore = lead.inv ≫ rightGoal :=
    congrArg (fun z => lead.inv ≫ z) (hNCore.trans hCaCore)
  change leftGoal = lead.inv ≫ rightGoal
  exact hLeftTransport.trans (hMoved.trans hRightTransport)

/-- The exact native counit-modification square for the actual forward
StrongTrans component and the mate-defined pointwise inverse naturality. -/
private theorem pointwiseInverseCounitSquare
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a)
    {a b : A} (f : a ⟶ b) :
    let m := pointwiseInverseNaturalityIso α e hom_eq f
    let ca := pointwiseInverseCounitAppIso α e hom_eq a
    let cb := pointwiseInverseCounitAppIso α e hom_eq b
    Q.map f ◁ cb.hom ≫
        (ρ_ (Q.map f)).hom ≫ (λ_ (Q.map f)).inv =
      (α_ (Q.map f) (e b).inv (α.app b)).inv ≫
        (m.hom ▷ α.app b) ≫
        (α_ (e a).inv (P.map f) (α.app b)).hom ≫
        ((e a).inv ◁ (α.naturality f).hom) ≫
        (α_ (e a).inv (α.app a) (Q.map f)).inv ≫
        (ca.hom ▷ Q.map f) := by
  let he : (fun x => (e x).hom) = α.app := funext hom_eq
  let rawH :=
    eqToIso
        (congrArg (fun z => P.map f ≫ z)
          (congrFun (rfl : α.app = α.app) b)) ≪≫
      α.naturality f ≪≫
      eqToIso
        (congrArg (fun z => z ≫ Q.map f)
          (congrFun (rfl : α.app = α.app) a)).symm
  let nH :=
    eqToIso (congrArg (fun z => P.map f ≫ z) (congrFun he b)) ≪≫
      rawH ≪≫
      eqToIso
        (congrArg (fun z => z ≫ Q.map f) (congrFun he a)).symm
  let mH := Bicategory.SpecifiedEquivalence.inverseNaturalityIso
    (e a).toSpecified (e b).toSpecified (P.map f) (Q.map f) nH
  let caH := eqToIso
      (congrArg (fun z => (e a).inv ≫ z) (congrFun he a)).symm ≪≫
    (e a).counit
  let cbH := eqToIso
      (congrArg (fun z => (e b).inv ≫ z) (congrFun he b)).symm ≪≫
    (e b).counit
  let nP := pointwiseForwardNaturalityIso α e hom_eq f
  let mP := pointwiseInverseNaturalityIso α e hom_eq f
  let caP := pointwiseInverseCounitAppIso α e hom_eq a
  let cbP := pointwiseInverseCounitAppIso α e hom_eq b
  have hAppA : congrFun he a = hom_eq a := Subsingleton.elim _ _
  have hAppB : congrFun he b = hom_eq b := Subsingleton.elim _ _
  have hRaw : rawH = α.naturality f := by
    dsimp only [rawH]
    simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  have hN : nH = nP := by
    dsimp only [nH, nP, pointwiseForwardNaturalityIso]
    rw [hAppA, hAppB, hRaw]
  have hM : mH = mP :=
    congrArg
      (fun z =>
        Bicategory.SpecifiedEquivalence.inverseNaturalityIso
          (e a).toSpecified (e b).toSpecified (P.map f) (Q.map f) z)
      hN
  have hCa : caH = caP := by
    dsimp only [caH, caP, pointwiseInverseCounitAppIso]
  have hCb : cbH = cbP := by
    dsimp only [cbH, cbP, pointwiseInverseCounitAppIso]
  have hRawHom : rawH.hom = (α.naturality f).hom :=
    congrArg Iso.hom hRaw
  have hMHom : mH.hom = mP.hom := congrArg Iso.hom hM
  have hCaHom : caH.hom = caP.hom := congrArg Iso.hom hCa
  have hCbHom : cbH.hom = cbP.hom := congrArg Iso.hom hCb
  have hHelper :=
    pointwiseInverseCounitSquare_of_family α e α.app he rfl f
  let helperLeft :=
    (Q.map f ◁ cbH.hom) ≫
      (ρ_ (Q.map f)).hom ≫ (λ_ (Q.map f)).inv
  let publicLeft :=
    (Q.map f ◁ cbP.hom) ≫
      (ρ_ (Q.map f)).hom ≫ (λ_ (Q.map f)).inv
  let helperRight :=
    (α_ (Q.map f) (e b).inv (α.app b)).inv ≫
      (mH.hom ▷ α.app b) ≫
      (α_ (e a).inv (P.map f) (α.app b)).hom ≫
      ((e a).inv ◁ rawH.hom) ≫
      (α_ (e a).inv (α.app a) (Q.map f)).inv ≫
      (caH.hom ▷ Q.map f)
  let rightM :=
    (α_ (Q.map f) (e b).inv (α.app b)).inv ≫
      (mP.hom ▷ α.app b) ≫
      (α_ (e a).inv (P.map f) (α.app b)).hom ≫
      ((e a).inv ◁ rawH.hom) ≫
      (α_ (e a).inv (α.app a) (Q.map f)).inv ≫
      (caH.hom ▷ Q.map f)
  let rightRaw :=
    (α_ (Q.map f) (e b).inv (α.app b)).inv ≫
      (mP.hom ▷ α.app b) ≫
      (α_ (e a).inv (P.map f) (α.app b)).hom ≫
      ((e a).inv ◁ (α.naturality f).hom) ≫
      (α_ (e a).inv (α.app a) (Q.map f)).inv ≫
      (caH.hom ▷ Q.map f)
  let publicRight :=
    (α_ (Q.map f) (e b).inv (α.app b)).inv ≫
      (mP.hom ▷ α.app b) ≫
      (α_ (e a).inv (P.map f) (α.app b)).hom ≫
      ((e a).inv ◁ (α.naturality f).hom) ≫
      (α_ (e a).inv (α.app a) (Q.map f)).inv ≫
      (caP.hom ▷ Q.map f)
  change helperLeft = helperRight at hHelper
  have hCbW :
      Q.map f ◁ cbH.hom = Q.map f ◁ cbP.hom :=
    congrArg (fun z => Q.map f ◁ z) hCbHom
  have hMW :
      mH.hom ▷ α.app b = mP.hom ▷ α.app b :=
    congrArg (fun z => z ▷ α.app b) hMHom
  have hRawW :
      (e a).inv ◁ rawH.hom =
        (e a).inv ◁ (α.naturality f).hom :=
    congrArg (fun z => (e a).inv ◁ z) hRawHom
  have hCaW :
      caH.hom ▷ Q.map f = caP.hom ▷ Q.map f :=
    congrArg (fun z => z ▷ Q.map f) hCaHom
  have hLeft : helperLeft = publicLeft :=
    congrArg
      (fun z => z ≫ (ρ_ (Q.map f)).hom ≫ (λ_ (Q.map f)).inv)
      hCbW
  have hMContext : helperRight = rightM :=
    congrArg
      (fun z =>
        (α_ (Q.map f) (e b).inv (α.app b)).inv ≫ z ≫
          (α_ (e a).inv (P.map f) (α.app b)).hom ≫
          ((e a).inv ◁ rawH.hom) ≫
          (α_ (e a).inv (α.app a) (Q.map f)).inv ≫
          (caH.hom ▷ Q.map f))
      hMW
  have hRawContext : rightM = rightRaw :=
    congrArg
      (fun z =>
        (α_ (Q.map f) (e b).inv (α.app b)).inv ≫
          (mP.hom ▷ α.app b) ≫
          (α_ (e a).inv (P.map f) (α.app b)).hom ≫ z ≫
          (α_ (e a).inv (α.app a) (Q.map f)).inv ≫
          (caH.hom ▷ Q.map f))
      hRawW
  have hCaContext : rightRaw = publicRight :=
    congrArg
      (fun z =>
        (α_ (Q.map f) (e b).inv (α.app b)).inv ≫
          (mP.hom ▷ α.app b) ≫
          (α_ (e a).inv (P.map f) (α.app b)).hom ≫
          ((e a).inv ◁ (α.naturality f).hom) ≫
          (α_ (e a).inv (α.app a) (Q.map f)).inv ≫ z)
      hCaW
  have hRight : helperRight = publicRight :=
    hMContext.trans (hRawContext.trans hCaContext)
  change publicLeft = publicRight
  exact hLeft.symm.trans (hHelper.trans hRight)

/-- The original pointwise counits assemble into the counit modification from
the chosen inverse followed by the forward transformation to the identity. -/
def pointwiseInverseCounitModIso
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) :
    pointwiseInverse α e hom_eq ≫ α ≅ 𝟙 Q :=
  StrongTrans.isoMk
    (fun a => pointwiseInverseCounitAppIso α e hom_eq a)
    (by
      intro a b f
      simp only [StrongTrans.categoryStruct_comp_naturality_hom,
        StrongTrans.categoryStruct_id_naturality_hom, pointwiseInverse_app,
        pointwiseInverse_naturality]
      have hSquare := pointwiseInverseCounitSquare
        (A := A) (B := B) (P := P) (Q := Q) α e hom_eq f
      let targetHom : Type vB := Q.obj a ⟶ Q.obj b
      let targetCategory : Category.{wB} targetHom := inferInstance
      have hAssoc :
          (α_ (Q.map f) (e b).inv (α.app b)).inv ≫
              ((pointwiseInverseNaturalityIso α e hom_eq f).hom ▷ α.app b) ≫
              (α_ (e a).inv (P.map f) (α.app b)).hom ≫
              ((e a).inv ◁ (α.naturality f).hom) ≫
              (α_ (e a).inv (α.app a) (Q.map f)).inv ≫
              ((pointwiseInverseCounitAppIso α e hom_eq a).hom ▷ Q.map f) =
            ((α_ (Q.map f) (e b).inv (α.app b)).inv ≫
              ((pointwiseInverseNaturalityIso α e hom_eq f).hom ▷ α.app b) ≫
              (α_ (e a).inv (P.map f) (α.app b)).hom ≫
              ((e a).inv ◁ (α.naturality f).hom) ≫
              (α_ (e a).inv (α.app a) (Q.map f)).inv) ≫
              ((pointwiseInverseCounitAppIso α e hom_eq a).hom ▷ Q.map f) := by
        simp only [@Category.assoc targetHom targetCategory]
      exact hSquare.trans hAssoc)

@[simp]
theorem pointwiseInverseCounitModIso_hom_app
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) (a : A) :
    (pointwiseInverseCounitModIso α e hom_eq).hom.as.app a =
      (pointwiseInverseCounitAppIso α e hom_eq a).hom :=
  rfl

@[simp]
theorem pointwiseInverseCounitModIso_inv_app
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) (a : A) :
    (pointwiseInverseCounitModIso α e hom_eq).inv.as.app a =
      (pointwiseInverseCounitAppIso α e hom_eq a).inv :=
  rfl

/-- Transporting only the forward one-cell of an actual pointwise equivalence
preserves its original left triangle. -/
private theorem pointwiseInverseObjectLeftTriangle
    {X Y : B} (E : X ≌ Y) (l : X ⟶ Y) (he : E.hom = l) :
    let unit := E.unit ≪≫
      eqToIso (congrArg (fun z => z ≫ E.inv) he)
    let counit := eqToIso
        (congrArg (fun z => E.inv ≫ z) he).symm ≪≫
      E.counit
    Bicategory.leftZigzagIso unit counit =
      λ_ l ≪≫ (ρ_ l).symm := by
  cases he
  simpa only [eqToIso_refl, Iso.trans_refl, Iso.refl_trans] using
    E.left_triangle

/-- The pointwise left triangles imply the native left triangle in the
bicategory of pseudofunctors and strong transformations. -/
private theorem pointwiseInverseLeftTriangle
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) :
    Bicategory.leftZigzagIso
        (pointwiseInverseUnitModIso α e hom_eq)
        (pointwiseInverseCounitModIso α e hom_eq) =
      λ_ α ≪≫ (ρ_ α).symm := by
  let instA : Bicategory.{wA, vA} A := inferInstance
  let instB : Bicategory.{wB, vB} B := inferInstance
  let β : @StrongTrans A instA B instB Q P :=
    pointwiseInverse α e hom_eq
  let U : @Iso (@StrongTrans A instA B instB P P)
      (@StrongTrans.homCategory A instA B instB P P)
      (@StrongTrans.id A instA B instB P)
      (@StrongTrans.vcomp A instA B instB P Q P α β) :=
    pointwiseInverseUnitModIso α e hom_eq
  let C : @Iso (@StrongTrans A instA B instB Q Q)
      (@StrongTrans.homCategory A instA B instB Q Q)
      (@StrongTrans.vcomp A instA B instB Q P Q β α)
      (@StrongTrans.id A instA B instB Q) :=
    pointwiseInverseCounitModIso α e hom_eq
  apply Iso.ext
  apply StrongTrans.homCategory.ext
  intro a
  let u := pointwiseInverseUnitAppIso α e hom_eq a
  let c := pointwiseInverseCounitAppIso α e hom_eq a
  let globalLeft : 𝟙 P ≫ α ≅ α ≫ 𝟙 Q := Bicategory.leftZigzagIso U C
  let objectLeft : 𝟙 (P.obj a) ≫ α.app a ≅ α.app a ≫ 𝟙 (Q.obj a) :=
    Bicategory.leftZigzagIso u c
  let globalRight : 𝟙 P ≫ α ≅ α ≫ 𝟙 Q := λ_ α ≪≫ (ρ_ α).symm
  let objectRight : 𝟙 (P.obj a) ≫ α.app a ≅ α.app a ≫ 𝟙 (Q.obj a) :=
    λ_ (α.app a) ≪≫ (ρ_ (α.app a)).symm
  have hLeftProject :
      globalLeft.hom.as.app a = objectLeft.hom := by
    rfl
  have hObject : objectLeft.hom = objectRight.hom :=
    congrArg Iso.hom
      (pointwiseInverseObjectLeftTriangle (e a) (α.app a) (hom_eq a))
  have hRightProject :
      globalRight.hom.as.app a = objectRight.hom := by
    rfl
  change globalLeft.hom.as.app a = globalRight.hom.as.app a
  exact hLeftProject.trans (hObject.trans hRightProject.symm)

/-- The global adjoint equivalence with the supplied forward transformation,
chosen inverse, and original pointwise unit and counit data. -/
def pointwiseEquivalence
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) :
    Bicategory.Equivalence P Q where
  hom := α
  inv := pointwiseInverse α e hom_eq
  unit := pointwiseInverseUnitModIso α e hom_eq
  counit := pointwiseInverseCounitModIso α e hom_eq
  left_triangle := by
    exact pointwiseInverseLeftTriangle (A := A) (B := B) (P := P) (Q := Q)
      α e hom_eq

@[simp]
theorem pointwiseEquivalence_hom
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) :
    (pointwiseEquivalence α e hom_eq).hom = α :=
  rfl

@[simp]
theorem pointwiseEquivalence_inv
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) :
    (pointwiseEquivalence α e hom_eq).inv =
      pointwiseInverse α e hom_eq :=
  rfl

@[simp]
theorem pointwiseEquivalence_unit
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) :
    (pointwiseEquivalence α e hom_eq).unit =
      pointwiseInverseUnitModIso α e hom_eq :=
  rfl

@[simp]
theorem pointwiseEquivalence_counit
    (α : P ⟶ Q) (e : ∀ a, P.obj a ≌ Q.obj a)
    (hom_eq : ∀ a, (e a).hom = α.app a) :
    (pointwiseEquivalence α e hom_eq).counit =
      pointwiseInverseCounitModIso α e hom_eq :=
  rfl

end CategoryTheory.Pseudofunctor.StrongTrans
