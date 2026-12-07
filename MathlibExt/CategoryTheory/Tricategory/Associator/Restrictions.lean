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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.SectionCoherence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Tricategory.Adjunction

/-!
# Restrictions of the tricategorical associator

The actual tricategorical associator restricted along a fixed first, middle,
last, or simultaneous first-and-last section.  Endpoint changes use complete
pseudofunctor equalities from the neutral `Prod.SectionCoherence` module.

-/

@[expose] public section

namespace CategoryTheory.TricategoryData

open Bicategory Pseudofunctor TricategoryStruct
open scoped Pseudofunctor.StrongTrans

universe x w v u

variable {T : Type u} [TricategoryData.{x, w, v, u} T]
variable {a b c d : T}

/-- Restriction of the actual tricategorical associator along a fixed first
one-cell. -/
def firstAssociatorRestriction (p : a ⟶ b) :
    Bicategory.Equivalence
      (((preComp p c).prodMap (Pseudofunctor.id (c ⟶ d))).comp
        (TricategoryStruct.comp' (a := a) (b := c) (c := d)))
      ((TricategoryStruct.comp' (a := b) (b := c) (c := d)).comp
        (preComp p d)) := by
  let JF : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ
      ((a ⟶ b) × ((b ⟶ c) × (c ⟶ d))) :=
    (Bicategory.Prod.sectR p ((b ⟶ c) × (c ⟶ d))).toPseudofunctor
  have firstAssociatorLeftBoundary :
    ((preComp p c).prodMap (Pseudofunctor.id (c ⟶ d))).comp
        (TricategoryStruct.comp' (a := a) (b := c) (c := d)) =
      (Bicategory.Prod.sectR p ((b ⟶ c) × (c ⟶ d))).toPseudofunctor.comp
        (compL a b c d) := by
    let JF : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ
        ((a ⟶ b) × ((b ⟶ c) × (c ⟶ d))) :=
      (Bicategory.Prod.sectR p ((b ⟶ c) × (c ⟶ d))).toPseudofunctor
    let U := Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)
    let Q : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) :=
      TricategoryStruct.comp'
    let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) :=
      TricategoryStruct.comp'
    let I23 := Pseudofunctor.id (c ⟶ d)
    let Rp : (b ⟶ c) ⥤ᵖ ((a ⟶ b) × (b ⟶ c)) :=
      (Bicategory.Prod.sectR p (b ⟶ c)).toPseudofunctor
    let V := Rp.prodMap I23
    let K : (b ⟶ c) ⥤ᵖ (a ⟶ c) := preComp p c
    have hFU : JF.comp U = V :=
      Pseudofunctor.sectR_comp_unassoc
        (A := (a ⟶ b)) (B := (b ⟶ c)) (C := (c ⟶ d)) p
    have hProd0 := Pseudofunctor.prodMap_comp Rp Q I23 I23
    have hId23 : I23.comp I23 = I23 := Pseudofunctor.id_comp' I23
    have hProd : V.comp (Q.prodMap I23) = K.prodMap I23 := by
      calc
        V.comp (Q.prodMap I23) =
            (Rp.comp Q).prodMap (I23.comp I23) := hProd0
        _ = (Rp.comp Q).prodMap I23 :=
          congrArg (fun W => (Rp.comp Q).prodMap W) hId23
        _ = K.prodMap I23 := rfl
    change (K.prodMap I23).comp P =
      JF.comp (U.comp ((Q.prodMap I23).comp P))
    symm
    calc
      JF.comp (U.comp ((Q.prodMap I23).comp P)) =
          (JF.comp U).comp ((Q.prodMap I23).comp P) :=
        (Pseudofunctor.comp_assoc JF U ((Q.prodMap I23).comp P)).symm
      _ = V.comp ((Q.prodMap I23).comp P) :=
        congrArg (fun W => W.comp ((Q.prodMap I23).comp P)) hFU
      _ = (V.comp (Q.prodMap I23)).comp P :=
        (Pseudofunctor.comp_assoc V (Q.prodMap I23) P).symm
      _ = (K.prodMap I23).comp P :=
        congrArg (fun W => W.comp P) hProd
  have firstAssociatorRightBoundary :
    (TricategoryStruct.comp' (a := b) (b := c) (c := d)).comp
        (preComp p d) =
      (Bicategory.Prod.sectR p ((b ⟶ c) × (c ⟶ d))).toPseudofunctor.comp
        (compR a b c d) := by
    let JF : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ
        ((a ⟶ b) × ((b ⟶ c) × (c ⟶ d))) :=
      (Bicategory.Prod.sectR p ((b ⟶ c) × (c ⟶ d))).toPseudofunctor
    let Q2 : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d) :=
      TricategoryStruct.comp'
    let P2 : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d) :=
      TricategoryStruct.comp'
    let I01 := Pseudofunctor.id (a ⟶ b)
    let Rpd : (b ⟶ d) ⥤ᵖ ((a ⟶ b) × (b ⟶ d)) :=
      (Bicategory.Prod.sectR p (b ⟶ d)).toPseudofunctor
    let Kd : (b ⟶ d) ⥤ᵖ (a ⟶ d) := preComp p d
    have hFR : JF.comp (I01.prodMap Q2) = Q2.comp Rpd :=
      Pseudofunctor.sectR_comp_prodMap p Q2
    change Q2.comp Kd = JF.comp ((I01.prodMap Q2).comp P2)
    symm
    calc
      JF.comp ((I01.prodMap Q2).comp P2) =
          (JF.comp (I01.prodMap Q2)).comp P2 :=
        (Pseudofunctor.comp_assoc JF (I01.prodMap Q2) P2).symm
      _ = (Q2.comp Rpd).comp P2 :=
        congrArg (fun W => W.comp P2) hFR
      _ = Q2.comp (Rpd.comp P2) :=
        Pseudofunctor.comp_assoc Q2 Rpd P2
      _ = Q2.comp Kd := rfl
  exact Bicategory.Equivalence.rebase
    firstAssociatorLeftBoundary
    firstAssociatorRightBoundary
    (Pseudofunctor.equivPfWhiskerLeft JF
      (associator (B := T) (a := a) (b := b) (c := c) (d := d)))

variable {y B z C : T}

/-- Restriction of the actual tricategorical associator with fixed first and
last one-cells. -/
def mixedAssociatorRestriction (c : y ⟶ B) (r : z ⟶ C) :
    Bicategory.Equivalence
      ((preComp c z).comp (postComp y r))
      ((postComp B r).comp (preComp c C)) := by
  let SL : (B ⟶ z) ⥤ᵖ ((B ⟶ z) × (z ⟶ C)) :=
    (Bicategory.Prod.sectL (B ⟶ z) r).toPseudofunctor
  let SR : ((B ⟶ z) × (z ⟶ C)) ⥤ᵖ
      ((y ⟶ B) × ((B ⟶ z) × (z ⟶ C))) :=
    (Bicategory.Prod.sectR c ((B ⟶ z) × (z ⟶ C))).toPseudofunctor
  let J := SL.comp SR
  have mixedAssociatorLeftBoundary :
    (preComp c z).comp (postComp y r) =
      (((Bicategory.Prod.sectL (B ⟶ z) r).toPseudofunctor.comp
        (Bicategory.Prod.sectR c ((B ⟶ z) × (z ⟶ C))).toPseudofunctor).comp
          (compL y B z C)) := by
    let SL : (B ⟶ z) ⥤ᵖ ((B ⟶ z) × (z ⟶ C)) :=
      (Bicategory.Prod.sectL (B ⟶ z) r).toPseudofunctor
    let SR : ((B ⟶ z) × (z ⟶ C)) ⥤ᵖ
        ((y ⟶ B) × ((B ⟶ z) × (z ⟶ C))) :=
      (Bicategory.Prod.sectR c ((B ⟶ z) × (z ⟶ C))).toPseudofunctor
    let J := SL.comp SR
    let U := Pseudofunctor.unassoc (y ⟶ B) (B ⟶ z) (z ⟶ C)
    let Q : ((y ⟶ B) × (B ⟶ z)) ⥤ᵖ (y ⟶ z) := comp'
    let P : ((y ⟶ z) × (z ⟶ C)) ⥤ᵖ (y ⟶ C) := comp'
    let I23 := Pseudofunctor.id (z ⟶ C)
    let Rc : (B ⟶ z) ⥤ᵖ ((y ⟶ B) × (B ⟶ z)) :=
      (Bicategory.Prod.sectR c (B ⟶ z)).toPseudofunctor
    let V := Rc.prodMap I23
    let K : (B ⟶ z) ⥤ᵖ (y ⟶ z) := preComp c z
    let SLy : (y ⟶ z) ⥤ᵖ ((y ⟶ z) × (z ⟶ C)) :=
      (Bicategory.Prod.sectL (y ⟶ z) r).toPseudofunctor
    let RY : (y ⟶ z) ⥤ᵖ (y ⟶ C) := postComp y r
    have hRU : SR.comp U = V :=
      Pseudofunctor.sectR_comp_unassoc
        (A := (y ⟶ B)) (B := (B ⟶ z)) (C := (z ⟶ C)) c
    have hJU : J.comp U = SL.comp V := by
      exact (Pseudofunctor.comp_assoc SL SR U).trans
        (congrArg (fun W => SL.comp W) hRU)
    have hProd0 := Pseudofunctor.prodMap_comp Rc Q I23 I23
    have hId23 : I23.comp I23 = I23 := Pseudofunctor.id_comp' I23
    have hProd : V.comp (Q.prodMap I23) = K.prodMap I23 := by
      calc
        V.comp (Q.prodMap I23) =
            (Rc.comp Q).prodMap (I23.comp I23) := hProd0
        _ = (Rc.comp Q).prodMap I23 :=
          congrArg (fun W => (Rc.comp Q).prodMap W) hId23
        _ = K.prodMap I23 := rfl
    have hSect : SL.comp (K.prodMap I23) = K.comp SLy :=
      Pseudofunctor.sectL_comp_prodMap K r
    change K.comp RY = J.comp (U.comp ((Q.prodMap I23).comp P))
    symm
    calc
      J.comp (U.comp ((Q.prodMap I23).comp P)) =
          (J.comp U).comp ((Q.prodMap I23).comp P) :=
        (Pseudofunctor.comp_assoc J U ((Q.prodMap I23).comp P)).symm
      _ = (SL.comp V).comp ((Q.prodMap I23).comp P) :=
        congrArg (fun W => W.comp ((Q.prodMap I23).comp P)) hJU
      _ = ((SL.comp V).comp (Q.prodMap I23)).comp P :=
        (Pseudofunctor.comp_assoc (SL.comp V) (Q.prodMap I23) P).symm
      _ = (SL.comp (V.comp (Q.prodMap I23))).comp P :=
        congrArg (fun W => W.comp P)
          (Pseudofunctor.comp_assoc SL V (Q.prodMap I23))
      _ = (SL.comp (K.prodMap I23)).comp P :=
        congrArg (fun W => (SL.comp W).comp P) hProd
      _ = (K.comp SLy).comp P :=
        congrArg (fun W => W.comp P) hSect
      _ = K.comp (SLy.comp P) := Pseudofunctor.comp_assoc K SLy P
      _ = K.comp RY := rfl
  have mixedAssociatorRightBoundary :
    (postComp B r).comp (preComp c C) =
      (((Bicategory.Prod.sectL (B ⟶ z) r).toPseudofunctor.comp
        (Bicategory.Prod.sectR c ((B ⟶ z) × (z ⟶ C))).toPseudofunctor).comp
          (compR y B z C)) := by
    let SL : (B ⟶ z) ⥤ᵖ ((B ⟶ z) × (z ⟶ C)) :=
      (Bicategory.Prod.sectL (B ⟶ z) r).toPseudofunctor
    let SR : ((B ⟶ z) × (z ⟶ C)) ⥤ᵖ
        ((y ⟶ B) × ((B ⟶ z) × (z ⟶ C))) :=
      (Bicategory.Prod.sectR c ((B ⟶ z) × (z ⟶ C))).toPseudofunctor
    let J := SL.comp SR
    let Q2 : ((B ⟶ z) × (z ⟶ C)) ⥤ᵖ (B ⟶ C) := comp'
    let P2 : ((y ⟶ B) × (B ⟶ C)) ⥤ᵖ (y ⟶ C) := comp'
    let I01 := Pseudofunctor.id (y ⟶ B)
    let RcC : (B ⟶ C) ⥤ᵖ ((y ⟶ B) × (B ⟶ C)) :=
      (Bicategory.Prod.sectR c (B ⟶ C)).toPseudofunctor
    let RB : (B ⟶ z) ⥤ᵖ (B ⟶ C) := postComp B r
    let CC : (B ⟶ C) ⥤ᵖ (y ⟶ C) := preComp c C
    have hSR : SR.comp (I01.prodMap Q2) = Q2.comp RcC :=
      Pseudofunctor.sectR_comp_prodMap c Q2
    change RB.comp CC = J.comp ((I01.prodMap Q2).comp P2)
    symm
    calc
      J.comp ((I01.prodMap Q2).comp P2) =
          (J.comp (I01.prodMap Q2)).comp P2 :=
        (Pseudofunctor.comp_assoc J (I01.prodMap Q2) P2).symm
      _ = (SL.comp (SR.comp (I01.prodMap Q2))).comp P2 :=
        congrArg (fun W => W.comp P2)
          (Pseudofunctor.comp_assoc SL SR (I01.prodMap Q2))
      _ = (SL.comp (Q2.comp RcC)).comp P2 :=
        congrArg (fun W => (SL.comp W).comp P2) hSR
      _ = ((SL.comp Q2).comp RcC).comp P2 :=
        congrArg (fun W => W.comp P2)
          (Pseudofunctor.comp_assoc SL Q2 RcC).symm
      _ = (SL.comp Q2).comp (RcC.comp P2) :=
        Pseudofunctor.comp_assoc (SL.comp Q2) RcC P2
      _ = RB.comp CC := rfl
  exact Bicategory.Equivalence.rebase
    mixedAssociatorLeftBoundary
    mixedAssociatorRightBoundary
    (Pseudofunctor.equivPfWhiskerLeft J
      (associator (B := T) (a := y) (b := B) (c := z) (d := C)))

/-- The actual mixed restriction retains the original forward associator component. -/
theorem mixedAssociatorRestriction_hom_app (p : a ⟶ b) (q : c ⟶ d) (f : b ⟶ c) :
    (mixedAssociatorRestriction p q).hom.app f = assoc₂ p f q := by
  unfold mixedAssociatorRestriction
  apply Pseudofunctor.rebase_hom_app
  exact HEq.rfl

/-- The actual mixed restriction retains the chosen inverse associator point. -/
theorem mixedAssociatorRestriction_inv_app (p : a ⟶ b) (q : c ⟶ d) (f : b ⟶ c) :
    (mixedAssociatorRestriction p q).inv.app f = assoc₂Inv p f q := by
  unfold mixedAssociatorRestriction
  apply Pseudofunctor.rebase_inv_app
  exact HEq.rfl

/-- Restriction of the actual tricategorical associator along a fixed middle
one-cell. -/
def middleAssociatorRestriction (q : b ⟶ c) :
    Bicategory.Equivalence
      (((postComp a q).prodMap (Pseudofunctor.id (c ⟶ d))).comp
        (TricategoryStruct.comp' (a := a) (b := c) (c := d)))
      (((Pseudofunctor.id (a ⟶ b)).prodMap (preComp q d)).comp
        (TricategoryStruct.comp' (a := a) (b := b) (c := d))) := by
  let Rq : (c ⟶ d) ⥤ᵖ ((b ⟶ c) × (c ⟶ d)) :=
    (Bicategory.Prod.sectR q (c ⟶ d)).toPseudofunctor
  let JM := (Pseudofunctor.id (a ⟶ b)).prodMap Rq
  have middleAssociatorLeftBoundary :
    ((postComp a q).prodMap (Pseudofunctor.id (c ⟶ d))).comp
        (TricategoryStruct.comp' (a := a) (b := c) (c := d)) =
      ((Pseudofunctor.id (a ⟶ b)).prodMap
        (Bicategory.Prod.sectR q (c ⟶ d)).toPseudofunctor).comp
          (compL a b c d) := by
    let Rq : (c ⟶ d) ⥤ᵖ ((b ⟶ c) × (c ⟶ d)) :=
      (Bicategory.Prod.sectR q (c ⟶ d)).toPseudofunctor
    let SLq : (a ⟶ b) ⥤ᵖ ((a ⟶ b) × (b ⟶ c)) :=
      (Bicategory.Prod.sectL (a ⟶ b) q).toPseudofunctor
    let I01 := Pseudofunctor.id (a ⟶ b)
    let JM := I01.prodMap Rq
    let U := Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)
    let Q : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) :=
      TricategoryStruct.comp'
    let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) :=
      TricategoryStruct.comp'
    let I23 := Pseudofunctor.id (c ⟶ d)
    let Kleft : (a ⟶ b) ⥤ᵖ (a ⟶ c) := postComp a q
    have hMU : JM.comp U = SLq.prodMap I23 :=
      Pseudofunctor.middleSection_comp_unassoc
        (A := (a ⟶ b)) (B := (b ⟶ c)) (C := (c ⟶ d)) q
    have hProd0 := Pseudofunctor.prodMap_comp SLq Q I23 I23
    have hId23 : I23.comp I23 = I23 := Pseudofunctor.id_comp' I23
    have hProd :
        (SLq.prodMap I23).comp (Q.prodMap I23) =
          Kleft.prodMap I23 := by
      calc
        (SLq.prodMap I23).comp (Q.prodMap I23) =
            (SLq.comp Q).prodMap (I23.comp I23) := hProd0
        _ = (SLq.comp Q).prodMap I23 :=
          congrArg (fun W => (SLq.comp Q).prodMap W) hId23
        _ = Kleft.prodMap I23 := rfl
    change (Kleft.prodMap I23).comp P =
      JM.comp (U.comp ((Q.prodMap I23).comp P))
    symm
    calc
      JM.comp (U.comp ((Q.prodMap I23).comp P)) =
          (JM.comp U).comp ((Q.prodMap I23).comp P) :=
        (Pseudofunctor.comp_assoc JM U ((Q.prodMap I23).comp P)).symm
      _ = (SLq.prodMap I23).comp ((Q.prodMap I23).comp P) :=
        congrArg (fun W => W.comp ((Q.prodMap I23).comp P)) hMU
      _ = ((SLq.prodMap I23).comp (Q.prodMap I23)).comp P :=
        (Pseudofunctor.comp_assoc (SLq.prodMap I23) (Q.prodMap I23) P).symm
      _ = (Kleft.prodMap I23).comp P :=
        congrArg (fun W => W.comp P) hProd
  have middleAssociatorRightBoundary :
    ((Pseudofunctor.id (a ⟶ b)).prodMap (preComp q d)).comp
        (TricategoryStruct.comp' (a := a) (b := b) (c := d)) =
      ((Pseudofunctor.id (a ⟶ b)).prodMap
        (Bicategory.Prod.sectR q (c ⟶ d)).toPseudofunctor).comp
          (compR a b c d) := by
    let Rq : (c ⟶ d) ⥤ᵖ ((b ⟶ c) × (c ⟶ d)) :=
      (Bicategory.Prod.sectR q (c ⟶ d)).toPseudofunctor
    let I01 := Pseudofunctor.id (a ⟶ b)
    let JM := I01.prodMap Rq
    let Q2 : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d) :=
      TricategoryStruct.comp'
    let P2 : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d) :=
      TricategoryStruct.comp'
    let Kright : (c ⟶ d) ⥤ᵖ (b ⟶ d) := preComp q d
    have hProd0 := Pseudofunctor.prodMap_comp I01 I01 Rq Q2
    have hId01 : I01.comp I01 = I01 := Pseudofunctor.id_comp' I01
    have hProd :
        JM.comp (I01.prodMap Q2) = I01.prodMap Kright := by
      calc
        JM.comp (I01.prodMap Q2) =
            (I01.comp I01).prodMap (Rq.comp Q2) := hProd0
        _ = I01.prodMap (Rq.comp Q2) :=
          congrArg (fun W => W.prodMap (Rq.comp Q2)) hId01
        _ = I01.prodMap Kright := rfl
    change (I01.prodMap Kright).comp P2 =
      JM.comp ((I01.prodMap Q2).comp P2)
    symm
    calc
      JM.comp ((I01.prodMap Q2).comp P2) =
          (JM.comp (I01.prodMap Q2)).comp P2 :=
        (Pseudofunctor.comp_assoc JM (I01.prodMap Q2) P2).symm
      _ = (I01.prodMap Kright).comp P2 :=
        congrArg (fun W => W.comp P2) hProd
  exact Bicategory.Equivalence.rebase
    middleAssociatorLeftBoundary
    middleAssociatorRightBoundary
    (Pseudofunctor.equivPfWhiskerLeft JM
      (associator (B := T) (a := a) (b := b) (c := c) (d := d)))

/-- Restriction of the actual tricategorical associator along a fixed last
one-cell. -/
def lastAssociatorRestriction (r : c ⟶ d) :
    Bicategory.Equivalence
      ((TricategoryStruct.comp' (a := a) (b := b) (c := c)).comp
        (postComp a r))
      (((Pseudofunctor.id (a ⟶ b)).prodMap (postComp b r)).comp
        (TricategoryStruct.comp' (a := a) (b := b) (c := d))) := by
  let SLr : (b ⟶ c) ⥤ᵖ ((b ⟶ c) × (c ⟶ d)) :=
    (Bicategory.Prod.sectL (b ⟶ c) r).toPseudofunctor
  let JL := (Pseudofunctor.id (a ⟶ b)).prodMap SLr
  have lastAssociatorLeftBoundary :
    (TricategoryStruct.comp' (a := a) (b := b) (c := c)).comp
        (postComp a r) =
      ((Pseudofunctor.id (a ⟶ b)).prodMap
        (Bicategory.Prod.sectL (b ⟶ c) r).toPseudofunctor).comp
          (compL a b c d) := by
    let SLr : (b ⟶ c) ⥤ᵖ ((b ⟶ c) × (c ⟶ d)) :=
      (Bicategory.Prod.sectL (b ⟶ c) r).toPseudofunctor
    let SLpair : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ
        (((a ⟶ b) × (b ⟶ c)) × (c ⟶ d)) :=
      (Bicategory.Prod.sectL ((a ⟶ b) × (b ⟶ c)) r).toPseudofunctor
    let I01 := Pseudofunctor.id (a ⟶ b)
    let JL := I01.prodMap SLr
    let U := Pseudofunctor.unassoc (a ⟶ b) (b ⟶ c) (c ⟶ d)
    let Q : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) :=
      TricategoryStruct.comp'
    let P : ((a ⟶ c) × (c ⟶ d)) ⥤ᵖ (a ⟶ d) :=
      TricategoryStruct.comp'
    let I23 := Pseudofunctor.id (c ⟶ d)
    let SLac : (a ⟶ c) ⥤ᵖ ((a ⟶ c) × (c ⟶ d)) :=
      (Bicategory.Prod.sectL (a ⟶ c) r).toPseudofunctor
    let Kleft : (a ⟶ c) ⥤ᵖ (a ⟶ d) := postComp a r
    have hLU : JL.comp U = SLpair :=
      Pseudofunctor.lastSection_comp_unassoc
        (A := (a ⟶ b)) (B := (b ⟶ c)) (C := (c ⟶ d)) r
    have hSect : SLpair.comp (Q.prodMap I23) = Q.comp SLac :=
      Pseudofunctor.sectL_comp_prodMap Q r
    change Q.comp Kleft = JL.comp (U.comp ((Q.prodMap I23).comp P))
    symm
    calc
      JL.comp (U.comp ((Q.prodMap I23).comp P)) =
          (JL.comp U).comp ((Q.prodMap I23).comp P) :=
        (Pseudofunctor.comp_assoc JL U ((Q.prodMap I23).comp P)).symm
      _ = SLpair.comp ((Q.prodMap I23).comp P) :=
        congrArg (fun W => W.comp ((Q.prodMap I23).comp P)) hLU
      _ = (SLpair.comp (Q.prodMap I23)).comp P :=
        (Pseudofunctor.comp_assoc SLpair (Q.prodMap I23) P).symm
      _ = (Q.comp SLac).comp P :=
        congrArg (fun W => W.comp P) hSect
      _ = Q.comp (SLac.comp P) :=
        Pseudofunctor.comp_assoc Q SLac P
      _ = Q.comp Kleft := rfl
  have lastAssociatorRightBoundary :
    ((Pseudofunctor.id (a ⟶ b)).prodMap (postComp b r)).comp
        (TricategoryStruct.comp' (a := a) (b := b) (c := d)) =
      ((Pseudofunctor.id (a ⟶ b)).prodMap
        (Bicategory.Prod.sectL (b ⟶ c) r).toPseudofunctor).comp
          (compR a b c d) := by
    let SLr : (b ⟶ c) ⥤ᵖ ((b ⟶ c) × (c ⟶ d)) :=
      (Bicategory.Prod.sectL (b ⟶ c) r).toPseudofunctor
    let I01 := Pseudofunctor.id (a ⟶ b)
    let JL := I01.prodMap SLr
    let Q2 : ((b ⟶ c) × (c ⟶ d)) ⥤ᵖ (b ⟶ d) :=
      TricategoryStruct.comp'
    let P2 : ((a ⟶ b) × (b ⟶ d)) ⥤ᵖ (a ⟶ d) :=
      TricategoryStruct.comp'
    let Kright : (b ⟶ c) ⥤ᵖ (b ⟶ d) := postComp b r
    have hProd0 := Pseudofunctor.prodMap_comp I01 I01 SLr Q2
    have hId01 : I01.comp I01 = I01 := Pseudofunctor.id_comp' I01
    have hProd :
        JL.comp (I01.prodMap Q2) = I01.prodMap Kright := by
      calc
        JL.comp (I01.prodMap Q2) =
            (I01.comp I01).prodMap (SLr.comp Q2) := hProd0
        _ = I01.prodMap (SLr.comp Q2) :=
          congrArg (fun W => W.prodMap (SLr.comp Q2)) hId01
        _ = I01.prodMap Kright := rfl
    change (I01.prodMap Kright).comp P2 =
      JL.comp ((I01.prodMap Q2).comp P2)
    symm
    calc
      JL.comp ((I01.prodMap Q2).comp P2) =
          (JL.comp (I01.prodMap Q2)).comp P2 :=
        (Pseudofunctor.comp_assoc JL (I01.prodMap Q2) P2).symm
      _ = (I01.prodMap Kright).comp P2 :=
        congrArg (fun W => W.comp P2) hProd
  exact Bicategory.Equivalence.rebase
    lastAssociatorLeftBoundary
    lastAssociatorRightBoundary
    (Pseudofunctor.equivPfWhiskerLeft JL
      (associator (B := T) (a := a) (b := b) (c := c) (d := d)))

end CategoryTheory.TricategoryData
