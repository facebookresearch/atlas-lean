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

public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.EqToHom
public import MathlibExt.CategoryTheory.Bicategory.HEq
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.Unit
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.RightUnitNaturality
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Reflection
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans

/-!
# Whole image of quasi-inverse reflection

The selected unit/counit automorphism, its generic conjugation cancellation,
and the complete whole reflected-image comparison. The middle and both
unit/counit bookends are derived separately from their actual selected data;
the whole conjugation definition pastes these complete comparisons.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wD vD uD wC vC uC wE vE uE

variable {D : Type uD} [instD : Bicategory.{wD, vD} D]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]
variable {E : Type uE} [instE : Bicategory.{wE, vE} E]

/-- Cancel conjugation of an image strong transformation by the restrictions
of a genuine endo-equivalence. -/
def endoEquivalenceConjugationIso
    {K0 K1 : D ⥤ᵖ C} {L : C ⥤ᵖ E}
    (A : Bicategory.Equivalence L L) (xi : K0 ⟶ K1) :
    let T := pfWhiskerRight xi L
    let E0 := equivPfWhiskerLeft K0 A
    let E1 := equivPfWhiskerLeft K1 A
    ((E0.inv ≫ T) ≫ E1.hom) ≅ T := by
  dsimp only
  let T := pfWhiskerRight xi L
  let E0 := equivPfWhiskerLeft K0 A
  let E1 := equivPfWhiskerLeft K1 A
  let square : (T ≫ E1.hom) ≅ (E0.hom ≫ T) :=
    interchanger xi A.hom
  let bent : T ≅ E0.inv ≫ (T ≫ E1.hom) :=
    E0.toSpecified.bendL square.symm
  exact α_ E0.inv T E1.hom ≪≫ bent.symm

/-- Object component of `endoEquivalenceConjugationIso`, retaining the actual
point equivalence and naturality square selected by `A`. -/
theorem endoEquivalenceConjugationIso_app
    {K0 K1 : D ⥤ᵖ C} {L : C ⥤ᵖ E}
    (A : Bicategory.Equivalence L L) (xi : K0 ⟶ K1) (d : D) :
    Pseudofunctor.modIsoApp (endoEquivalenceConjugationIso A xi) d =
      let A0 := Bicategory.Equivalence.appEquiv A (K0.obj d)
      let A1 := Bicategory.Equivalence.appEquiv A (K1.obj d)
      let t := L.map (xi.app d)
      let squareApp := A.hom.naturality (xi.app d)
      α_ A0.inv t A1.hom ≪≫
        (A0.toSpecified.bendL squareApp.symm).symm := by
  apply Iso.ext
  rfl


/-- Replace double postcomposition along a supplied counit equivalence by
the actual left/right counit caps and a given strong transformation.

No quasi-inverse unit or invertibility of the given transformation is required. -/
def middleReplacementIso
    (I : E ⥤ᵖ C) (L : C ⥤ᵖ E)
    (V : Bicategory.Equivalence (I.comp L) (Pseudofunctor.id E))
    {T0 T1 : D ⥤ᵖ E} (t : Pseudofunctor.StrongTrans T0 T1) :
    let J := I.comp L
    let S0l := (T0.comp I).comp L
    let S1l := (T1.comp I).comp L
    let S0r := T0.comp J
    let S1r := T1.comp J
    let h0 : S0l = S0r := Pseudofunctor.comp_assoc T0 I L
    let h1 : S1l = S1r := Pseudofunctor.comp_assoc T1 I L
    let RM := Pseudofunctor.pfWhiskerRight
      (Pseudofunctor.pfWhiskerRight t I) L
    let E0 := Pseudofunctor.equivPfWhiskerLeft T0 V
    let E1 := Pseudofunctor.equivPfWhiskerLeft T1 V
    let leftCapRaw := E0.hom ≫ Pseudofunctor.compCompIdHom T0
    let leftCapLeft : Pseudofunctor.StrongTrans S0l T0 := by
      rw [h0]
      exact leftCapRaw
    let rightCapRaw := Pseudofunctor.compCompIdInv T1 ≫ E1.inv
    let rightCapLeft : Pseudofunctor.StrongTrans T1 S1l := by
      rw [h1]
      exact rightCapRaw
    RM ≅ (leftCapLeft ≫ t) ≫ rightCapLeft := by
  dsimp only
  let J := I.comp L
  let S0l := (T0.comp I).comp L
  let S1l := (T1.comp I).comp L
  let S0r := T0.comp J
  let S1r := T1.comp J
  let h0 : S0l = S0r := Pseudofunctor.comp_assoc T0 I L
  let h1 : S1l = S1r := Pseudofunctor.comp_assoc T1 I L
  let RM := Pseudofunctor.pfWhiskerRight
    (Pseudofunctor.pfWhiskerRight t I) L
  let E0 := Pseudofunctor.equivPfWhiskerLeft T0 V
  let E1 := Pseudofunctor.equivPfWhiskerLeft T1 V
  let Tid := Pseudofunctor.pfWhiskerRight t (Pseudofunctor.id E)
  let Cright : Pseudofunctor.StrongTrans S0r S1r :=
    (E0.hom ≫ Tid) ≫ E1.inv
  let Cleft : Pseudofunctor.StrongTrans S0l S1l := by
    rw [h0, h1]
    exact Cright
  let middleUnit :=
    (Pseudofunctor.compCompIdHom T0 ≫ t) ≫
      Pseudofunctor.compCompIdInv T1
  let Cunit : Pseudofunctor.StrongTrans S0r S1r :=
    (E0.hom ≫ middleUnit) ≫ E1.inv
  let CunitLeft : Pseudofunctor.StrongTrans S0l S1l := by
    rw [h0, h1]
    exact Cunit
  let leftCapRaw := E0.hom ≫ Pseudofunctor.compCompIdHom T0
  let leftCapLeft : Pseudofunctor.StrongTrans S0l T0 := by
    rw [h0]
    exact leftCapRaw
  let rightCapRaw := Pseudofunctor.compCompIdInv T1 ≫ E1.inv
  let rightCapLeft : Pseudofunctor.StrongTrans T1 S1l := by
    rw [h1]
    exact rightCapRaw
  let middleRightRaw := Pseudofunctor.pfWhiskerRight t J
  letI middleRightHomCategory :
      Category (@Pseudofunctor.StrongTrans
        D instD E instE S0r S1r) :=
    @Pseudofunctor.StrongTrans.homCategory
      D instD E instE S0r S1r
  let middleCore : middleRightRaw ≅ Cright := by
    let hInter : (middleRightRaw ≫ E1.hom) ≅ (E0.hom ≫ Tid) :=
      Pseudofunctor.interchanger t V.hom
    exact ((Bicategory.rightUnitor (B := Pseudofunctor D E) middleRightRaw)).symm ≪≫
      Bicategory.whiskerLeftIso middleRightRaw E1.unit ≪≫
      (α_ middleRightRaw E1.hom E1.inv).symm ≪≫
      Bicategory.whiskerRightIso hInter E1.inv
  letI assocBoundaryHomCategory :
      Category (@Pseudofunctor.StrongTrans
        D instD E instE S0r S1l) :=
    @Pseudofunctor.StrongTrans.homCategory
      D instD E instE S0r S1l
  let middleAssocBoundary :
      let x : Pseudofunctor.StrongTrans S0r S0l := eqToHom h0.symm
      x ≫ RM ≅ x ≫ Cleft := by
    dsimp only
    let x : Pseudofunctor.StrongTrans S0r S0l := eqToHom h0.symm
    let y : Pseudofunctor.StrongTrans S1r S1l := eqToHom h1.symm
    have hM : HEq RM middleRightRaw :=
      Pseudofunctor.pfWhiskerRight_comp_pf
        (F := T0) (F' := T1) (G := I) (H := L) t
    let Ctransport :=
      Pseudofunctor.StrongTrans.transportEndpoints h0 h1 Cright
    have hOld : Cleft = Ctransport :=
      Pseudofunctor.StrongTrans.transportEndpoints_eq_rw h0 h1 Cright
    have hC : HEq Cright Cleft :=
      (Pseudofunctor.StrongTrans.transportEndpoints_heq h0 h1 Cright).trans
        (heq_of_eq hOld.symm)
    let sourceRectangle : middleRightRaw ≫ y ≅ x ≫ RM :=
      Bicategory.isoCompEqToHomOfHEq h0.symm h1.symm hM.symm
    let transportedCore : middleRightRaw ≫ y ≅ x ≫ Cleft :=
      Bicategory.transportIsoOfHEq h0.symm h1.symm
        (x := x) (y := y) rfl rfl middleCore hC
    exact sourceRectangle.symm ≪≫ transportedCore
  letI assocTargetHomCategory :
      Category (@Pseudofunctor.StrongTrans
        D instD E instE S0l S1l) :=
    @Pseudofunctor.StrongTrans.homCategory
      D instD E instE S0l S1l
  let middleAssoc : RM ≅ Cleft := by
    let x : Pseudofunctor.StrongTrans S0r S0l := eqToHom h0.symm
    let boundary : x ≫ RM ≅ x ≫ Cleft := middleAssocBoundary
    let X : Bicategory.Equivalence S0r S0l :=
      Bicategory.Equivalence.eqToEquiv h0.symm
    have hX : X.hom = x :=
      Bicategory.Equivalence.eqToEquiv_hom h0.symm
    let BX : X.hom ≫ RM ≅ X.hom ≫ Cleft := by
      rw [hX]
      exact boundary
    let Xs := X.toSpecified
    let hBend : RM ≅ Xs.inv ≫ (Xs.hom ≫ Cleft) :=
      Xs.bendL BX
    exact hBend ≪≫
      (α_ Xs.inv Xs.hom Cleft).symm ≪≫
      Bicategory.whiskerRightIso Xs.counit Cleft ≪≫
      Bicategory.leftUnitor (B := Pseudofunctor D E)
        (a := S0l) (b := S1l) Cleft
  let rightIdentityTransport : Tid ≅ middleUnit := by
    let IdE : E ⥤ᵖ E := Pseudofunctor.id E
    let eG := (Pseudofunctor.compCompIdEquiv T1).toSpecified
    let square :
        (Pseudofunctor.hcomp t (𝟙 IdE) ≫ eG.hom) ≅
          (Pseudofunctor.compCompIdHom T0 ≫ t) :=
      Pseudofunctor.rightUnitNaturalityIso t
    let bent : Pseudofunctor.hcomp t (𝟙 IdE) ≅
        (Pseudofunctor.compCompIdHom T0 ≫ t) ≫ eG.inv :=
      eG.bendR square
    change Tid ≅ middleUnit
    exact ((Bicategory.rightUnitor (B := Pseudofunctor D E) Tid)).symm ≪≫ bent
  let middleRightIdentityRaw : Cright ≅ Cunit :=
    Bicategory.whiskerRightIso
      (Bicategory.whiskerLeftIso E0.hom rightIdentityTransport) E1.inv
  let middleRightIdentity : Cleft ≅ CunitLeft := by
    let Ct := Pseudofunctor.StrongTrans.transportEndpoints h0 h1 Cright
    let Ut := Pseudofunctor.StrongTrans.transportEndpoints h0 h1 Cunit
    have hCL : Cleft = Ct :=
      Pseudofunctor.StrongTrans.transportEndpoints_eq_rw h0 h1 Cright
    have hUL : CunitLeft = Ut :=
      Pseudofunctor.StrongTrans.transportEndpoints_eq_rw h0 h1 Cunit
    have hC : HEq Cleft Cright :=
      (heq_of_eq hCL).trans
        (Pseudofunctor.StrongTrans.transportEndpoints_heq h0 h1 Cright).symm
    have hU : HEq CunitLeft Cunit :=
      (heq_of_eq hUL).trans
        (Pseudofunctor.StrongTrans.transportEndpoints_heq h0 h1 Cunit).symm
    exact Pseudofunctor.StrongTrans.transportIsoEndpoints
      h0 h1 hC hU middleRightIdentityRaw
  let factorLeft : @Pseudofunctor.StrongTrans
      D instD E instE S0l S1l :=
    @Pseudofunctor.StrongTrans.vcomp
      D instD E instE S0l T1 S1l
      (@Pseudofunctor.StrongTrans.vcomp
        D instD E instE S0l T0 T1 leftCapLeft t) rightCapLeft
  let middleFactor : @Iso
      (@Pseudofunctor.StrongTrans D instD E instE S0l S1l)
      (@Pseudofunctor.StrongTrans.homCategory D instD E instE S0l S1l)
      CunitLeft factorLeft := by
    let mfA := E0.hom
    let mfB := Pseudofunctor.compCompIdHom T0
    let mfC := t
    let mfD := Pseudofunctor.compCompIdInv T1
    let mfE := E1.inv
    let factorRaw : Pseudofunctor.StrongTrans S0r S1r :=
      (leftCapRaw ≫ mfC) ≫ rightCapRaw
    let rawIso : Cunit ≅ factorRaw :=
      (α_ mfA ((mfB ≫ mfC) ≫ mfD) mfE) ≪≫
        Bicategory.whiskerLeftIso mfA (α_ (mfB ≫ mfC) mfD mfE) ≪≫
        Bicategory.whiskerLeftIso mfA (α_ mfB mfC (mfD ≫ mfE)) ≪≫
        (α_ mfA mfB (mfC ≫ (mfD ≫ mfE))).symm ≪≫
        (α_ (mfA ≫ mfB) mfC (mfD ≫ mfE)).symm
    let Ct := Pseudofunctor.StrongTrans.transportEndpoints h0 h1 Cunit
    let Lt := Pseudofunctor.StrongTrans.transportEndpoints h0 rfl leftCapRaw
    let Rt := Pseudofunctor.StrongTrans.transportEndpoints rfl h1 rightCapRaw
    have hCEq : CunitLeft = Ct :=
      Pseudofunctor.StrongTrans.transportEndpoints_eq_rw h0 h1 Cunit
    have hLEq : leftCapLeft = Lt :=
      Pseudofunctor.StrongTrans.transportEndpoints_eq_rw h0 rfl leftCapRaw
    have hREq : rightCapLeft = Rt :=
      Pseudofunctor.StrongTrans.transportEndpoints_eq_rw rfl h1 rightCapRaw
    have hC : HEq CunitLeft Cunit :=
      (heq_of_eq hCEq).trans
        (Pseudofunctor.StrongTrans.transportEndpoints_heq h0 h1 Cunit).symm
    have hL : HEq leftCapLeft leftCapRaw :=
      (heq_of_eq hLEq).trans
        (Pseudofunctor.StrongTrans.transportEndpoints_heq h0 rfl leftCapRaw).symm
    have hR : HEq rightCapLeft rightCapRaw :=
      (heq_of_eq hREq).trans
        (Pseudofunctor.StrongTrans.transportEndpoints_heq rfl h1 rightCapRaw).symm
    have hHead : HEq (leftCapLeft ≫ mfC) (leftCapRaw ≫ mfC) :=
      Bicategory.heq_bicat_comp h0 rfl rfl hL HEq.rfl
    have hFactor : HEq factorLeft factorRaw :=
      Bicategory.heq_bicat_comp h0 rfl h1 hHead hR
    exact Pseudofunctor.StrongTrans.transportIsoEndpoints
      h0 h1 hC hFactor rawIso
  exact middleAssoc ≪≫ middleRightIdentity ≪≫ middleFactor

end CategoryTheory.Pseudofunctor

@[expose] public section

namespace CategoryTheory.Pseudofunctor.QuasiInverse

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wD vD uD wC vC uC wE vE uE

variable {D : Type uD} [instD : Bicategory.{wD, vD} D]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]
variable {E : Type uE} [instE : Bicategory.{wE, vE} E]

/-- The natural automorphism of `L` measuring the mismatch between the
independently selected quasi-inverse unit and counit. -/
def reflectionAutomorphism (L : C ⥤ᵖ E) (Q : L.QuasiInverse) :
    Bicategory.Equivalence L L := by
  let I := Q.inverse
  let U := Q.unitEquiv.symm
  let V := Q.counitEquiv
  let AleftRaw := Pseudofunctor.equivPfWhiskerRight L U
  let hLeftSource : L = (Pseudofunctor.id C).comp L :=
    (Pseudofunctor.id_comp' L).symm
  let hLeftTarget : L.comp (I.comp L) = (L.comp I).comp L :=
    (Pseudofunctor.comp_assoc L I L).symm
  let Aleft : Bicategory.Equivalence L (L.comp (I.comp L)) :=
    Bicategory.Equivalence.rebase hLeftSource hLeftTarget AleftRaw
  let ArightRaw := Pseudofunctor.equivPfWhiskerLeft L V
  let hRightTarget : L = L.comp (Pseudofunctor.id E) :=
    (Pseudofunctor.comp_id' L).symm
  let Aright : Bicategory.Equivalence (L.comp (I.comp L)) L :=
    Bicategory.Equivalence.rebase rfl hRightTarget ArightRaw
  exact Aleft.trans Aright

/-- Forward component of the whole unit/counit automorphism. -/
theorem reflectionAutomorphism_hom_app
    (L : C ⥤ᵖ E) (Q : L.QuasiInverse) (c : C) :
    (reflectionAutomorphism L Q).hom.app c =
      L.map (Q.unitEquiv.inv.app c) ≫
        Q.counitEquiv.hom.app (L.obj c) := by
  let I := Q.inverse
  let U := Q.unitEquiv.symm
  let V := Q.counitEquiv
  let AleftRaw := Pseudofunctor.equivPfWhiskerRight L U
  let hLeftSource : L = (Pseudofunctor.id C).comp L :=
    (Pseudofunctor.id_comp' L).symm
  let hLeftTarget : L.comp (I.comp L) = (L.comp I).comp L :=
    (Pseudofunctor.comp_assoc L I L).symm
  let Aleft : Bicategory.Equivalence L (L.comp (I.comp L)) :=
    Bicategory.Equivalence.rebase hLeftSource hLeftTarget AleftRaw
  let ArightRaw := Pseudofunctor.equivPfWhiskerLeft L V
  let hRightTarget : L = L.comp (Pseudofunctor.id E) :=
    (Pseudofunctor.comp_id' L).symm
  let Aright : Bicategory.Equivalence (L.comp (I.comp L)) L :=
    Bicategory.Equivalence.rebase rfl hRightTarget ArightRaw
  have hLeft : Aleft.hom.app c = L.map (Q.unitEquiv.inv.app c) :=
    Pseudofunctor.rebase_hom_app
      hLeftSource hLeftTarget AleftRaw c
      (L.map (Q.unitEquiv.inv.app c)) HEq.rfl
  have hRight : Aright.hom.app c =
      Q.counitEquiv.hom.app (L.obj c) :=
    Pseudofunctor.rebase_hom_app
      rfl hRightTarget ArightRaw c
      (Q.counitEquiv.hom.app (L.obj c)) HEq.rfl
  change Aleft.hom.app c ≫ Aright.hom.app c = _
  rw [hLeft, hRight]
  rfl

/-- Inverse component of the whole unit/counit automorphism. -/
theorem reflectionAutomorphism_inv_app
    (L : C ⥤ᵖ E) (Q : L.QuasiInverse) (c : C) :
    (reflectionAutomorphism L Q).inv.app c =
      Q.counitEquiv.inv.app (L.obj c) ≫
        L.map (Q.unitEquiv.hom.app c) := by
  let I := Q.inverse
  let U := Q.unitEquiv.symm
  let V := Q.counitEquiv
  let AleftRaw := Pseudofunctor.equivPfWhiskerRight L U
  let hLeftSource : L = (Pseudofunctor.id C).comp L :=
    (Pseudofunctor.id_comp' L).symm
  let hLeftTarget : L.comp (I.comp L) = (L.comp I).comp L :=
    (Pseudofunctor.comp_assoc L I L).symm
  let Aleft : Bicategory.Equivalence L (L.comp (I.comp L)) :=
    Bicategory.Equivalence.rebase hLeftSource hLeftTarget AleftRaw
  let ArightRaw := Pseudofunctor.equivPfWhiskerLeft L V
  let hRightTarget : L = L.comp (Pseudofunctor.id E) :=
    (Pseudofunctor.comp_id' L).symm
  let Aright : Bicategory.Equivalence (L.comp (I.comp L)) L :=
    Bicategory.Equivalence.rebase rfl hRightTarget ArightRaw
  have hRight : Aright.inv.app c =
      Q.counitEquiv.inv.app (L.obj c) :=
    Pseudofunctor.rebase_inv_app
      rfl hRightTarget ArightRaw c
      (Q.counitEquiv.inv.app (L.obj c)) HEq.rfl
  have hLeft : Aleft.inv.app c = L.map (Q.unitEquiv.hom.app c) :=
    Pseudofunctor.rebase_inv_app
      hLeftSource hLeftTarget AleftRaw c
      (L.map (Q.unitEquiv.hom.app c)) HEq.rfl
  change Aright.inv.app c ≫ Aleft.inv.app c = _
  rw [hRight, hLeft]
  rfl


/-- The actual inverse-unit/counit right bookend of reflection, derived
from the selected quasi-inverse without a supplied middle transformation. -/
def reflectionRightOuterIso
    (L : C ⥤ᵖ E) (Q : L.QuasiInverse) (K : D ⥤ᵖ C) :
    let I := Q.inverse
    let J := I.comp L
    let T1 := K.comp L
    let S1l := (T1.comp I).comp L
    let S1r := T1.comp J
    let h1 : S1l = S1r := Pseudofunctor.comp_assoc T1 I L
    let U := Q.unitEquiv.symm
    let V := Q.counitEquiv
    let nu1 : Bicategory.Equivalence K (T1.comp I) :=
      Bicategory.Equivalence.rebase
        (Pseudofunctor.comp_id' K).symm
        (Pseudofunctor.comp_assoc K L I)
        (Pseudofunctor.equivPfWhiskerLeft K U)
    let R1 := Pseudofunctor.pfWhiskerRight nu1.inv L
    let E1 := Pseudofunctor.equivPfWhiskerLeft T1 V
    let rightCapRaw := Pseudofunctor.compCompIdInv T1 ≫ E1.inv
    let rightCapLeft : Pseudofunctor.StrongTrans T1 S1l := by
      rw [h1]
      exact rightCapRaw
    let A := reflectionAutomorphism L Q
    let A1 := Pseudofunctor.equivPfWhiskerLeft K A
    rightCapLeft ≫ R1 ≅ A1.inv := by
  dsimp only
  let I := Q.inverse
  let J := I.comp L
  let T1 := K.comp L
  let S1l := (T1.comp I).comp L
  let S1r := T1.comp J
  let h1 : S1l = S1r := Pseudofunctor.comp_assoc T1 I L
  let U := Q.unitEquiv.symm
  let V := Q.counitEquiv
  let nu1 : Bicategory.Equivalence K (T1.comp I) :=
    Bicategory.Equivalence.rebase
      (Pseudofunctor.comp_id' K).symm
      (Pseudofunctor.comp_assoc K L I)
      (Pseudofunctor.equivPfWhiskerLeft K U)
  let R1 := Pseudofunctor.pfWhiskerRight nu1.inv L
  let E1 := Pseudofunctor.equivPfWhiskerLeft T1 V
  let rightCapRaw := Pseudofunctor.compCompIdInv T1 ≫ E1.inv
  let rightCapLeft : Pseudofunctor.StrongTrans T1 S1l := by
    rw [h1]
    exact rightCapRaw
  let AleftRaw := Pseudofunctor.equivPfWhiskerRight L U
  let hLeftSource : L = (Pseudofunctor.id C).comp L :=
    (Pseudofunctor.id_comp' L).symm
  let hLeftTarget : L.comp J = (L.comp I).comp L :=
    (Pseudofunctor.comp_assoc L I L).symm
  let Aleft : Bicategory.Equivalence L (L.comp J) :=
    Bicategory.Equivalence.rebase hLeftSource hLeftTarget AleftRaw
  let ArightRaw := Pseudofunctor.equivPfWhiskerLeft L V
  let hRightTarget : L = L.comp (Pseudofunctor.id E) :=
    (Pseudofunctor.comp_id' L).symm
  let Aright : Bicategory.Equivalence (L.comp J) L :=
    Bicategory.Equivalence.rebase rfl hRightTarget ArightRaw
  let A := reflectionAutomorphism L Q
  let A1 := Pseudofunctor.equivPfWhiskerLeft K A
  let A1right := Pseudofunctor.pfWhiskerLeft K Aright.inv
  let A1left := Pseudofunctor.pfWhiskerLeft K Aleft.inv
  let Cright1 := K.comp (L.comp J)
  let hAssoc1 : S1r = Cright1 := Pseudofunctor.comp_assoc K L J
  let ePath : Cright1 = S1l := hAssoc1.symm.trans h1.symm
  let qPath : Cright1 ⟶ S1l := eqToHom ePath
  let qPathInv : S1l ⟶ Cright1 := eqToHom ePath.symm
  let rTail := Pseudofunctor.StrongTrans.transportEndpoints rfl h1 E1.inv
  have hrTail : HEq rTail E1.inv :=
    (Pseudofunctor.StrongTrans.transportEndpoints_heq rfl h1 E1.inv).symm
  have hAright : HEq Aright.inv ArightRaw.inv :=
    Bicategory.Equivalence.rebase_inv rfl hRightTarget ArightRaw
  have hRightRaw : HEq A1right
      (Pseudofunctor.pfWhiskerLeft K ArightRaw.inv) :=
    Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs
      K hRightTarget rfl ArightRaw.inv hAright
  have hNestedRight : HEq E1.inv
      (Pseudofunctor.pfWhiskerLeft K ArightRaw.inv) := by
    change HEq
      (Pseudofunctor.pfWhiskerLeft (K.comp L) V.inv)
      (Pseudofunctor.pfWhiskerLeft K
        (Pseudofunctor.pfWhiskerLeft L V.inv))
    exact Pseudofunctor.pfWhiskerLeft_comp_pf V.inv
  have hCapAtom : HEq A1right rTail :=
    hRightRaw.trans (hNestedRight.symm.trans hrTail.symm)
  letI rightCapHomCategory :
      Category (@Pseudofunctor.StrongTrans
        D instD E instE T1 S1l) :=
    @Pseudofunctor.StrongTrans.homCategory
      D instD E instE T1 S1l
  let capTransport : (A1right ≫ qPath) ≅
      (Pseudofunctor.compCompIdInv T1 ≫ rTail) :=
    Bicategory.transportIsoOfHEq
      (Pseudofunctor.comp_id' T1).symm ePath
      (Pseudofunctor.compCompIdInv_eqToHom T1) rfl
      (Iso.refl A1right) hCapAtom
  have hCapEq : rightCapLeft =
      Pseudofunctor.StrongTrans.transportEndpoints rfl h1 rightCapRaw :=
    Pseudofunctor.StrongTrans.transportEndpoints_eq_rw rfl h1 rightCapRaw
  have hCapRaw : HEq rightCapLeft rightCapRaw :=
    (heq_of_eq hCapEq).trans
      (Pseudofunctor.StrongTrans.transportEndpoints_heq
        rfl h1 rightCapRaw).symm
  have hTailRaw : HEq
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.compCompIdInv T1) rTail) rightCapRaw :=
    Bicategory.heq_bicat_comp
      (H := Pseudofunctor D E)
      (X := T1) (X' := T1)
      (Y := T1.comp (Pseudofunctor.id E))
      (Y' := T1.comp (Pseudofunctor.id E))
      (Z := S1l) (Z' := S1r)
      (f := Pseudofunctor.compCompIdInv T1)
      (f' := Pseudofunctor.compCompIdInv T1)
      (g := rTail) (g' := E1.inv)
      rfl rfl h1 HEq.rfl hrTail
  have hRightCap : rightCapLeft =
      Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.compCompIdInv T1) rTail :=
    eq_of_heq (hCapRaw.trans hTailRaw.symm)
  let capEq := eqToIso hRightCap
  let capIsoRight : rightCapLeft ≅ A1right ≫ qPath :=
    capEq ≪≫ capTransport.symm
  have hNu1 : HEq nu1.inv
      (Pseudofunctor.equivPfWhiskerLeft K U).inv :=
    Bicategory.Equivalence.rebase_inv
      (Pseudofunctor.comp_id' K).symm
      (Pseudofunctor.comp_assoc K L I)
      (Pseudofunctor.equivPfWhiskerLeft K U)
  have hR1raw : HEq R1
      (Pseudofunctor.pfWhiskerRight
        (Pseudofunctor.equivPfWhiskerLeft K U).inv L) :=
    Pseudofunctor.pfWhiskerRight_heq_of_endpoint_eqs
      (Pseudofunctor.comp_assoc K L I)
      (Pseudofunctor.comp_id' K).symm
      (Pseudofunctor.equivPfWhiskerLeft K U).inv hNu1 L
  have hMixedInv : HEq
      (Pseudofunctor.pfWhiskerRight
        (Pseudofunctor.equivPfWhiskerLeft K U).inv L)
      (Pseudofunctor.pfWhiskerLeft K AleftRaw.inv) := by
    change HEq
      (Pseudofunctor.pfWhiskerRight
        (Pseudofunctor.pfWhiskerLeft K U.inv) L)
      (Pseudofunctor.pfWhiskerLeft K
        (Pseudofunctor.pfWhiskerRight U.inv L))
    exact Pseudofunctor.pfWhiskerRight_pfWhiskerLeft U.inv
  have hAleftInv : HEq Aleft.inv AleftRaw.inv :=
    Bicategory.Equivalence.rebase_inv hLeftSource hLeftTarget AleftRaw
  have hLeftInv : HEq A1left
      (Pseudofunctor.pfWhiskerLeft K AleftRaw.inv) :=
    Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs
      K hLeftTarget hLeftSource AleftRaw.inv hAleftInv
  have hReturn : HEq R1 A1left :=
    hR1raw.trans (hMixedInv.trans hLeftInv.symm)
  let returnTransport : (R1 ≫ 𝟙 T1) ≅ (qPathInv ≫ A1left) :=
    Bicategory.transportIsoOfHEq ePath.symm rfl rfl rfl
      (Iso.refl R1) hReturn
  let returnIso : R1 ≅ qPathInv ≫ A1left :=
    ((Bicategory.rightUnitor (B := Pseudofunctor D E) R1)).symm ≪≫ returnTransport
  let cancelPair : qPath ≫ qPathInv ≅ 𝟙 Cright1 :=
    (Bicategory.eqToHomTransIso ePath ePath.symm).symm
  let cancelTail : qPath ≫ (qPathInv ≫ A1left) ≅ A1left :=
    (α_ qPath qPathInv A1left).symm ≪≫
      Bicategory.whiskerRightIso cancelPair A1left ≪≫
        (Bicategory.leftUnitor (B := Pseudofunctor D E) A1left)
  let rightPaste : rightCapLeft ≫ R1 ≅ A1right ≫ A1left :=
    Bicategory.whiskerRightIso capIsoRight R1 ≪≫
      Bicategory.whiskerLeftIso (A1right ≫ qPath) returnIso ≪≫
      α_ A1right qPath (qPathInv ≫ A1left) ≪≫
      Bicategory.whiskerLeftIso A1right cancelTail
  have hRightTargetFinal : A1right ≫ A1left = A1.inv := by
    change
      Pseudofunctor.pfWhiskerLeft K Aright.inv ≫
          Pseudofunctor.pfWhiskerLeft K Aleft.inv =
        Pseudofunctor.pfWhiskerLeft K (Aright.inv ≫ Aleft.inv)
    exact (Pseudofunctor.pfWhiskerLeft_vcomp
      K Aright.inv Aleft.inv).symm
  exact rightPaste ≪≫ eqToIso hRightTargetFinal

/-- The actual unit/counit left bookend of reflection, derived from the
selected quasi-inverse without a supplied middle transformation. -/
def reflectionLeftOuterIso
    (L : C ⥤ᵖ E) (Q : L.QuasiInverse) (K : D ⥤ᵖ C) :
    let I := Q.inverse
    let J := I.comp L
    let T0 := K.comp L
    let S0l := (T0.comp I).comp L
    let S0r := T0.comp J
    let h0 : S0l = S0r := Pseudofunctor.comp_assoc T0 I L
    let U := Q.unitEquiv.symm
    let V := Q.counitEquiv
    let nu0 : Bicategory.Equivalence K (T0.comp I) :=
      Bicategory.Equivalence.rebase
        (Pseudofunctor.comp_id' K).symm
        (Pseudofunctor.comp_assoc K L I)
        (Pseudofunctor.equivPfWhiskerLeft K U)
    let R0 := Pseudofunctor.pfWhiskerRight nu0.hom L
    let E0 := Pseudofunctor.equivPfWhiskerLeft T0 V
    let leftCapRaw := E0.hom ≫ Pseudofunctor.compCompIdHom T0
    let leftCapLeft : Pseudofunctor.StrongTrans S0l T0 := by
      rw [h0]
      exact leftCapRaw
    let A := reflectionAutomorphism L Q
    let A0 := Pseudofunctor.equivPfWhiskerLeft K A
    R0 ≫ leftCapLeft ≅ A0.hom := by
  dsimp only
  let I := Q.inverse
  let J := I.comp L
  let T0 := K.comp L
  let S0l := (T0.comp I).comp L
  let S0r := T0.comp J
  let h0 : S0l = S0r := Pseudofunctor.comp_assoc T0 I L
  let U := Q.unitEquiv.symm
  let V := Q.counitEquiv
  let nu0 : Bicategory.Equivalence K (T0.comp I) :=
    Bicategory.Equivalence.rebase
      (Pseudofunctor.comp_id' K).symm
      (Pseudofunctor.comp_assoc K L I)
      (Pseudofunctor.equivPfWhiskerLeft K U)
  let R0 := Pseudofunctor.pfWhiskerRight nu0.hom L
  let E0 := Pseudofunctor.equivPfWhiskerLeft T0 V
  let leftCapRaw := E0.hom ≫ Pseudofunctor.compCompIdHom T0
  let leftCapLeft : Pseudofunctor.StrongTrans S0l T0 := by
    rw [h0]
    exact leftCapRaw
  let AleftRaw := Pseudofunctor.equivPfWhiskerRight L U
  let hLeftSource : L = (Pseudofunctor.id C).comp L :=
    (Pseudofunctor.id_comp' L).symm
  let hLeftTarget : L.comp J = (L.comp I).comp L :=
    (Pseudofunctor.comp_assoc L I L).symm
  let Aleft : Bicategory.Equivalence L (L.comp J) :=
    Bicategory.Equivalence.rebase hLeftSource hLeftTarget AleftRaw
  let ArightRaw := Pseudofunctor.equivPfWhiskerLeft L V
  let hRightTarget : L = L.comp (Pseudofunctor.id E) :=
    (Pseudofunctor.comp_id' L).symm
  let Aright : Bicategory.Equivalence (L.comp J) L :=
    Bicategory.Equivalence.rebase rfl hRightTarget ArightRaw
  let A := reflectionAutomorphism L Q
  let A0 := Pseudofunctor.equivPfWhiskerLeft K A
  let A0left := Pseudofunctor.pfWhiskerLeft K Aleft.hom
  let A0right := Pseudofunctor.pfWhiskerLeft K Aright.hom
  let nested0 := K.comp (L.comp J)
  let hA0 : S0r = nested0 := Pseudofunctor.comp_assoc K L J
  let hX0 : S0l = nested0 := h0.trans hA0
  let A0rightLeft : Pseudofunctor.StrongTrans S0l T0 := by
    rw [hX0]
    exact A0right
  let leftCapRawIso : leftCapRaw ≅ eqToHom hA0 ≫ A0right := by
    let nestedRaw :=
      Pseudofunctor.pfWhiskerLeft K
        (Pseudofunctor.pfWhiskerLeft L V.hom)
    have hAssoc : HEq E0.hom nestedRaw :=
      Pseudofunctor.pfWhiskerLeft_comp_pf V.hom
    have hRebase : HEq ArightRaw.hom Aright.hom :=
      (Bicategory.Equivalence.rebase_hom
        rfl hRightTarget ArightRaw).symm
    have hNested : HEq nestedRaw A0right :=
      Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs
        K rfl (Pseudofunctor.comp_id' L) Aright.hom hRebase
    have hCell : HEq E0.hom A0right := hAssoc.trans hNested
    let rectangle := Bicategory.isoCompEqToHomOfHEq
      hA0 (Pseudofunctor.comp_id' T0) hCell
    have hCap : Pseudofunctor.compCompIdHom T0 =
        eqToHom (Pseudofunctor.comp_id' T0) :=
      Pseudofunctor.compCompIdHom_eqToHom T0
    exact eqToIso (congrArg (fun k => E0.hom ≫ k) hCap) ≪≫ rectangle
  letI leftCapHomCategory :
      Category (@Pseudofunctor.StrongTrans
        D instD E instE S0l T0) :=
    @Pseudofunctor.StrongTrans.homCategory
      D instD E instE S0l T0
  let leftCapIso : leftCapLeft ≅ A0rightLeft := by
    let CapT := Pseudofunctor.StrongTrans.transportEndpoints h0 rfl leftCapRaw
    let A0T := Pseudofunctor.StrongTrans.transportEndpoints hX0 rfl A0right
    have hCapEq : leftCapLeft = CapT :=
      Pseudofunctor.StrongTrans.transportEndpoints_eq_rw h0 rfl leftCapRaw
    have hA0Eq : A0rightLeft = A0T :=
      Pseudofunctor.StrongTrans.transportEndpoints_eq_rw hX0 rfl A0right
    have hCap : HEq leftCapLeft leftCapRaw :=
      (heq_of_eq hCapEq).trans
        (Pseudofunctor.StrongTrans.transportEndpoints_heq h0 rfl leftCapRaw).symm
    have hA0cell : HEq A0rightLeft A0right :=
      (heq_of_eq hA0Eq).trans
        (Pseudofunctor.StrongTrans.transportEndpoints_heq hX0 rfl A0right).symm
    let qS : Pseudofunctor.StrongTrans S0l S0r := eqToHom h0
    let qA : Pseudofunctor.StrongTrans S0r nested0 := eqToHom hA0
    let qX : Pseudofunctor.StrongTrans S0l nested0 := eqToHom hX0
    let capBoundary : leftCapLeft ≅ qS ≫ leftCapRaw :=
      (Bicategory.rightUnitor (B := Pseudofunctor D E)
        (a := S0l) (b := T0) leftCapLeft).symm ≪≫
        Bicategory.isoCompEqToHomOfHEq h0 rfl hCap
    let liftRaw := Bicategory.whiskerLeftIso qS leftCapRawIso
    let reassociate := (α_ qS qA A0right).symm
    let mergePath := Bicategory.whiskerRightIso
      (Bicategory.eqToHomTransIso h0 hA0).symm A0right
    let terminal : qX ≫ A0right ≅ A0rightLeft :=
      (Bicategory.isoCompEqToHomOfHEq hX0 rfl hA0cell).symm ≪≫
        (Bicategory.rightUnitor (B := Pseudofunctor D E) A0rightLeft)
    exact capBoundary ≪≫ liftRaw ≪≫ reassociate ≪≫ mergePath ≪≫ terminal
  let mappedUnit : R0 ≫ eqToHom hX0 ≅ A0left := by
    have hNu : HEq nu0.hom
        (Pseudofunctor.equivPfWhiskerLeft K U).hom :=
      Bicategory.Equivalence.rebase_hom
        (Pseudofunctor.comp_id' K).symm
        (Pseudofunctor.comp_assoc K L I)
        (Pseudofunctor.equivPfWhiskerLeft K U)
    have hR0 : HEq R0
        (Pseudofunctor.pfWhiskerRight
          (Pseudofunctor.equivPfWhiskerLeft K U).hom L) :=
      Pseudofunctor.pfWhiskerRight_heq_of_endpoint_eqs
        (Pseudofunctor.comp_id' K).symm
        (Pseudofunctor.comp_assoc K L I)
        (Pseudofunctor.equivPfWhiskerLeft K U).hom hNu L
    have hMixed : HEq
        (Pseudofunctor.pfWhiskerRight
          (Pseudofunctor.equivPfWhiskerLeft K U).hom L)
        (Pseudofunctor.pfWhiskerLeft K AleftRaw.hom) :=
      Pseudofunctor.pfWhiskerRight_pfWhiskerLeft U.hom
    have hLeftRaw : HEq Aleft.hom AleftRaw.hom :=
      Bicategory.Equivalence.rebase_hom
        hLeftSource hLeftTarget AleftRaw
    have hLeft : HEq A0left
        (Pseudofunctor.pfWhiskerLeft K AleftRaw.hom) :=
      Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs
        K hLeftSource hLeftTarget AleftRaw.hom hLeftRaw
    have hRA : HEq R0 A0left := hR0.trans (hMixed.trans hLeft.symm)
    exact Bicategory.isoCompEqToHomOfHEq rfl hX0 hRA ≪≫
      (Bicategory.leftUnitor (B := Pseudofunctor D E) A0left)
  let terminal : eqToHom hX0 ≫ A0right ≅ A0rightLeft := by
    let A0T := Pseudofunctor.StrongTrans.transportEndpoints hX0 rfl A0right
    have hEq : A0rightLeft = A0T :=
      Pseudofunctor.StrongTrans.transportEndpoints_eq_rw hX0 rfl A0right
    have hT : HEq A0right A0T :=
      Pseudofunctor.StrongTrans.transportEndpoints_heq hX0 rfl A0right
    have hCell : HEq A0rightLeft A0right :=
      (heq_of_eq hEq).trans hT.symm
    exact (Bicategory.isoCompEqToHomOfHEq hX0 rfl hCell).symm ≪≫
      (Bicategory.rightUnitor (B := Pseudofunctor D E) A0rightLeft)
  let first := Bicategory.whiskerLeftIso R0 leftCapIso
  let second := Bicategory.whiskerLeftIso R0 terminal.symm
  let third := (α_ R0 (eqToHom hX0) A0right).symm
  let fourth := Bicategory.whiskerRightIso mappedUnit A0right
  have hTarget : A0left ≫ A0right = A0.hom := by
    change
      Pseudofunctor.pfWhiskerLeft K Aleft.hom ≫
          Pseudofunctor.pfWhiskerLeft K Aright.hom =
        Pseudofunctor.pfWhiskerLeft K (Aleft.hom ≫ Aright.hom)
    exact (Pseudofunctor.pfWhiskerLeft_vcomp
      K Aleft.hom Aright.hom).symm
  exact first ≪≫ second ≪≫ third ≪≫ fourth ≪≫ eqToIso hTarget

/-- The image of the reflected transformation is the supplied
transformation conjugated by the selected unit/counit automorphism. Its
middle and both bookends are derived separately and pasted here. -/
def reflectionConjugationIso
    (L : C ⥤ᵖ E) (Q : L.QuasiInverse)
    {K0 K1 : D ⥤ᵖ C}
    (tau : Bicategory.Equivalence (K0.comp L) (K1.comp L)) :
    let xi := (reflectEquivalence L Q tau).hom
    let M := Pseudofunctor.pfWhiskerRight xi L
    let A := reflectionAutomorphism L Q
    let A0 := Pseudofunctor.equivPfWhiskerLeft K0 A
    let A1 := Pseudofunctor.equivPfWhiskerLeft K1 A
    M ≅ (A0.hom ≫ tau.hom) ≫ A1.inv := by
  dsimp only
  let I := Q.inverse
  let J := I.comp L
  let T0 := K0.comp L
  let T1 := K1.comp L
  let S0l := (T0.comp I).comp L
  let S1l := (T1.comp I).comp L
  let S0r := T0.comp J
  let S1r := T1.comp J
  let h0 : S0l = S0r := Pseudofunctor.comp_assoc T0 I L
  let h1 : S1l = S1r := Pseudofunctor.comp_assoc T1 I L
  let U := Q.unitEquiv.symm
  let V := Q.counitEquiv
  let nu0 : Bicategory.Equivalence K0 (T0.comp I) :=
    Bicategory.Equivalence.rebase
      (Pseudofunctor.comp_id' K0).symm
      (Pseudofunctor.comp_assoc K0 L I)
      (Pseudofunctor.equivPfWhiskerLeft K0 U)
  let nu1 : Bicategory.Equivalence K1 (T1.comp I) :=
    Bicategory.Equivalence.rebase
      (Pseudofunctor.comp_id' K1).symm
      (Pseudofunctor.comp_assoc K1 L I)
      (Pseudofunctor.equivPfWhiskerLeft K1 U)
  let middle : Bicategory.Equivalence (T0.comp I) (T1.comp I) :=
    Pseudofunctor.equivPfWhiskerRight I tau
  let xi : @Pseudofunctor.StrongTrans D instD C instC K0 K1 :=
    (reflectEquivalence L Q tau).hom
  let M : @Pseudofunctor.StrongTrans D instD E instE T0 T1 :=
    Pseudofunctor.pfWhiskerRight xi L
  let R0 : @Pseudofunctor.StrongTrans D instD E instE T0 S0l :=
    Pseudofunctor.pfWhiskerRight nu0.hom L
  let RM : @Pseudofunctor.StrongTrans D instD E instE S0l S1l :=
    Pseudofunctor.pfWhiskerRight middle.hom L
  let R1 : @Pseudofunctor.StrongTrans D instD E instE S1l T1 :=
    Pseudofunctor.pfWhiskerRight nu1.inv L
  let E0 := Pseudofunctor.equivPfWhiskerLeft T0 V
  let E1 := Pseudofunctor.equivPfWhiskerLeft T1 V
  let leftCapRaw : @Pseudofunctor.StrongTrans D instD E instE S0r T0 :=
    Pseudofunctor.StrongTrans.vcomp E0.hom (Pseudofunctor.compCompIdHom T0)
  let leftCapLeft : @Pseudofunctor.StrongTrans D instD E instE S0l T0 := by
    rw [h0]
    exact leftCapRaw
  let rightCapRaw : @Pseudofunctor.StrongTrans D instD E instE T1 S1r :=
    Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.compCompIdInv T1) E1.inv
  let rightCapLeft : @Pseudofunctor.StrongTrans D instD E instE T1 S1l := by
    rw [h1]
    exact rightCapRaw
  let A := reflectionAutomorphism L Q
  let A0 := Pseudofunctor.equivPfWhiskerLeft K0 A
  let A1 := Pseudofunctor.equivPfWhiskerLeft K1 A
  let a0 : @Pseudofunctor.StrongTrans D instD E instE T0 T0 := A0.hom
  let a1 : @Pseudofunctor.StrongTrans D instD E instE T1 T1 := A1.inv
  let t : @Pseudofunctor.StrongTrans D instD E instE T0 T1 := tau.hom
  let HC : Category (@Pseudofunctor.StrongTrans D instD E instE T0 T1) :=
    @Pseudofunctor.StrongTrans.homCategory D instD E instE T0 T1
  let split : @Pseudofunctor.StrongTrans D instD E instE T0 T1 :=
    @Pseudofunctor.StrongTrans.vcomp D instD E instE T0 S1l T1
      (@Pseudofunctor.StrongTrans.vcomp D instD E instE T0 S0l S1l R0 RM) R1
  let factor : @Pseudofunctor.StrongTrans D instD E instE S0l S1l :=
    @Pseudofunctor.StrongTrans.vcomp D instD E instE S0l T1 S1l
      (@Pseudofunctor.StrongTrans.vcomp D instD E instE S0l T0 T1 leftCapLeft t)
      rightCapLeft
  let framed : @Pseudofunctor.StrongTrans D instD E instE T0 T1 :=
    @Pseudofunctor.StrongTrans.vcomp D instD E instE T0 S1l T1
      (@Pseudofunctor.StrongTrans.vcomp D instD E instE T0 S0l S1l R0 factor) R1
  let leftPair : @Pseudofunctor.StrongTrans D instD E instE T0 T0 :=
    @Pseudofunctor.StrongTrans.vcomp D instD E instE T0 S0l T0 R0 leftCapLeft
  let rightPair : @Pseudofunctor.StrongTrans D instD E instE T1 T1 :=
    @Pseudofunctor.StrongTrans.vcomp D instD E instE T1 S1l T1 rightCapLeft R1
  let grouped : @Pseudofunctor.StrongTrans D instD E instE T0 T1 :=
    @Pseudofunctor.StrongTrans.vcomp D instD E instE T0 T1 T1
      (@Pseudofunctor.StrongTrans.vcomp D instD E instE T0 T0 T1 leftPair t)
      rightPair
  let leftApplied : @Pseudofunctor.StrongTrans D instD E instE T0 T1 :=
    @Pseudofunctor.StrongTrans.vcomp D instD E instE T0 T1 T1
      (@Pseudofunctor.StrongTrans.vcomp D instD E instE T0 T0 T1 a0 t) rightPair
  let target : @Pseudofunctor.StrongTrans D instD E instE T0 T1 :=
    @Pseudofunctor.StrongTrans.vcomp D instD E instE T0 T1 T1
      (@Pseudofunctor.StrongTrans.vcomp D instD E instE T0 T0 T1 a0 t) a1
  let imageSplit : @Iso
      (@Pseudofunctor.StrongTrans D instD E instE T0 T1) HC M split := by
    have hXi : xi =
        @Pseudofunctor.StrongTrans.vcomp D instD C instC K0 (T1.comp I) K1
          (@Pseudofunctor.StrongTrans.vcomp D instD C instC
            K0 (T0.comp I) (T1.comp I) nu0.hom middle.hom) nu1.inv :=
      reflectEquivalence_hom L Q tau
    exact eqToIso
        (congrArg (fun z : Pseudofunctor.StrongTrans K0 K1 =>
          Pseudofunctor.pfWhiskerRight z L) hXi) ≪≫
      Pseudofunctor.pfWhiskerRightVcomp
        (η := Pseudofunctor.StrongTrans.vcomp nu0.hom middle.hom)
        (η' := nu1.inv) (H := L) ≪≫
      Bicategory.whiskerRightIso
        (Pseudofunctor.pfWhiskerRightVcomp
          (η := nu0.hom) (η' := middle.hom) (H := L)) R1
  let leftOuter : @Iso
      (@Pseudofunctor.StrongTrans D instD E instE T0 T0)
      (@Pseudofunctor.StrongTrans.homCategory D instD E instE T0 T0)
      leftPair a0 :=
    reflectionLeftOuterIso L Q K0
  let rightOuter : @Iso
      (@Pseudofunctor.StrongTrans D instD E instE T1 T1)
      (@Pseudofunctor.StrongTrans.homCategory D instD E instE T1 T1)
      rightPair a1 :=
    reflectionRightOuterIso L Q K1
  let middleReplacement : @Iso
      (@Pseudofunctor.StrongTrans D instD E instE S0l S1l)
      (@Pseudofunctor.StrongTrans.homCategory D instD E instE S0l S1l)
      RM factor :=
    Pseudofunctor.middleReplacementIso I L V t
  let framedMiddle : @Iso
      (@Pseudofunctor.StrongTrans D instD E instE T0 T1) HC split framed :=
    Bicategory.whiskerRightIso
      (B := Pseudofunctor D E) (a := T0) (b := S1l) (c := T1)
      (f := Pseudofunctor.StrongTrans.vcomp R0 RM)
      (g := Pseudofunctor.StrongTrans.vcomp R0 factor)
      (Bicategory.whiskerLeftIso
        (B := Pseudofunctor D E) (a := T0) (b := S0l) (c := S1l)
        (g := RM) (h := factor) R0 middleReplacement) R1
  let frameReassociate : @Iso
      (@Pseudofunctor.StrongTrans D instD E instE T0 T1) HC framed grouped :=
    (Bicategory.associator
      (B := Pseudofunctor D E) (a := T0) (b := S0l) (c := S1l) (d := T1)
      R0 factor R1) ≪≫
      Bicategory.whiskerLeftIso
        (B := Pseudofunctor D E) (a := T0) (b := S0l) (c := T1)
        (g := Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp leftCapLeft t) rightCapLeft) R1)
        (h := Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp leftCapLeft t) rightPair)
        R0 (Bicategory.associator
          (B := Pseudofunctor D E) (a := S0l) (b := T1) (c := S1l) (d := T1)
          (Pseudofunctor.StrongTrans.vcomp leftCapLeft t) rightCapLeft R1) ≪≫
      Bicategory.whiskerLeftIso
        (B := Pseudofunctor D E) (a := T0) (b := S0l) (c := T1)
        (g := Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp leftCapLeft t) rightPair)
        (h := Pseudofunctor.StrongTrans.vcomp
          leftCapLeft (Pseudofunctor.StrongTrans.vcomp t rightPair))
        R0 (Bicategory.associator
          (B := Pseudofunctor D E) (a := S0l) (b := T0) (c := T1) (d := T1)
          leftCapLeft t rightPair) ≪≫
      (Bicategory.associator
        (B := Pseudofunctor D E) (a := T0) (b := S0l) (c := T0) (d := T1)
        R0 leftCapLeft (Pseudofunctor.StrongTrans.vcomp t rightPair)).symm ≪≫
      (Bicategory.associator
        (B := Pseudofunctor D E) (a := T0) (b := T0) (c := T1) (d := T1)
        leftPair t rightPair).symm
  let applyLeft : @Iso
      (@Pseudofunctor.StrongTrans D instD E instE T0 T1) HC grouped leftApplied :=
    Bicategory.whiskerRightIso
      (B := Pseudofunctor D E) (a := T0) (b := T1) (c := T1)
      (f := Pseudofunctor.StrongTrans.vcomp leftPair t)
      (g := Pseudofunctor.StrongTrans.vcomp a0 t)
      (Bicategory.whiskerRightIso
        (B := Pseudofunctor D E) (a := T0) (b := T0) (c := T1)
        (f := leftPair) (g := a0) leftOuter t) rightPair
  let applyRight : @Iso
      (@Pseudofunctor.StrongTrans D instD E instE T0 T1) HC leftApplied target :=
    Bicategory.whiskerLeftIso
      (B := Pseudofunctor D E) (a := T0) (b := T1) (c := T1)
      (g := rightPair) (h := a1)
      (Pseudofunctor.StrongTrans.vcomp a0 t) rightOuter
  exact imageSplit ≪≫ framedMiddle ≪≫ frameReassociate ≪≫ applyLeft ≪≫ applyRight

/-- The image of the reflected forward transformation under `L` is whole-Iso
to the originally supplied forward transformation.  The conjugation formula is
derived locally; both selected automorphism counits are then canceled. -/
def reflectEquivalenceHomImageModIso
    (L : C ⥤ᵖ E) (Q : L.QuasiInverse)
    {K0 K1 : D ⥤ᵖ C}
    (tau : Bicategory.Equivalence (K0.comp L) (K1.comp L)) :
    Pseudofunctor.pfWhiskerRight
        (reflectEquivalence L Q tau).hom L ≅ tau.hom := by
  let xi := (reflectEquivalence L Q tau).hom
  let M := Pseudofunctor.pfWhiskerRight xi L
  let A := reflectionAutomorphism L Q
  let A0 := Pseudofunctor.equivPfWhiskerLeft K0 A
  let A1 := Pseudofunctor.equivPfWhiskerLeft K1 A
  let C : M ≅ (A0.hom ≫ tau.hom) ≫ A1.inv :=
    reflectionConjugationIso L Q tau
  let a := A0.inv
  let b := A0.hom
  let c := tau.hom
  let d := A1.inv
  let e := A1.hom
  let undoConjugation : M ≅ ((a ≫ M) ≫ e) :=
    (Pseudofunctor.endoEquivalenceConjugationIso A xi).symm
  let liftC : ((a ≫ M) ≫ e) ≅
      (a ≫ ((b ≫ c) ≫ d)) ≫ e :=
    Bicategory.whiskerRightIso
      (Bicategory.whiskerLeftIso a C) e
  let regroup :
      (a ≫ ((b ≫ c) ≫ d)) ≫ e ≅
        ((a ≫ b) ≫ c) ≫ (d ≫ e) :=
    (α_ a ((b ≫ c) ≫ d) e) ≪≫
      Bicategory.whiskerLeftIso a (α_ (b ≫ c) d e) ≪≫
      Bicategory.whiskerLeftIso a (α_ b c (d ≫ e)) ≪≫
      (α_ a b (c ≫ (d ≫ e))).symm ≪≫
      (α_ (a ≫ b) c (d ≫ e)).symm
  let cancelA0 : (a ≫ b) ≫ c ≅ c :=
    Bicategory.whiskerRightIso A0.counit c ≪≫
      (Bicategory.leftUnitor (B := Pseudofunctor D E) c)
  let cancelLeftPair :
      ((a ≫ b) ≫ c) ≫ (d ≫ e) ≅ c ≫ (d ≫ e) :=
    Bicategory.whiskerRightIso cancelA0 (d ≫ e)
  let cancelRightPair : c ≫ (d ≫ e) ≅
      c ≫ 𝟙 (K1.comp L) :=
    Bicategory.whiskerLeftIso c A1.counit
  exact undoConjugation ≪≫ liftC ≪≫ regroup ≪≫
    cancelLeftPair ≪≫ cancelRightPair ≪≫
      (Bicategory.rightUnitor (B := Pseudofunctor D E) c)

end CategoryTheory.Pseudofunctor.QuasiInverse
