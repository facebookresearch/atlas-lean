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

public import MathlibExt.CategoryTheory.Bicategory.EndConjugation.Word
public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Struct
public import MathlibExt.CategoryTheory.StrictThreeCategory.IdentityEnd
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndMonoidal
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Strict conjugated interchange with arbitrary unit-isomorphic padding

The complete strict word is transported to the unit-padded word through the
specified padding isomorphism. All horizontal maps, compositor directions,
conjugation constraints and chosen equivalence caps are retained.
-/

@[expose] public section

namespace CategoryTheory.StrictThreeCategory

open CategoryTheory Category Bicategory Pseudofunctor MonoidalCategory
  TricategoryStruct TricategoryData Bicategory.EndConjugation
open scoped Bicategory Pseudofunctor.StrongTrans TricategoryCells CategoryTheory.Prod

universe uC vC wC xC

/-- The complete pure strict conjugated interchange word. -/
def strictConjugatedInterchangeWord
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (d : (C.idOne a : C.One a a) ≌ C.compOne f f)
    (E X Y : C.Two f f) (e : E ≅ C.idTwo f) :=
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let H := TricategoryStruct.comp' (B := T)
    (a := aT) (b := aT) (c := aT)
  let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
  let p0 : p ⟶ p := (E, X)
  let p1 : p ⟶ p := (Y, E)
  let p0' : p ⟶ p := (Y, E)
  let p1' : p ⟶ p := (E, X)
  let eY : C.Three (C.compTwoOne E Y)
      (C.compTwoOne (C.idTwo f) Y) :=
    C.compThreeOne e.hom (C.idThree Y)
  let lY : C.Three (C.compTwoOne (C.idTwo f) Y) Y :=
    eqToHom (C.twoOneIdLeft Y)
  let Xe : C.Three (C.compTwoOne X E)
      (C.compTwoOne X (C.idTwo f)) :=
    C.compThreeOne (C.idThree X) e.hom
  let rX : C.Three (C.compTwoOne X (C.idTwo f)) X :=
    eqToHom (C.twoOneIdRight X)
  let rYInv : C.Three Y (C.compTwoOne Y (C.idTwo f)) :=
    eqToHom (C.twoOneIdRight Y).symm
  let YeInv : C.Three (C.compTwoOne Y (C.idTwo f))
      (C.compTwoOne Y E) :=
    C.compThreeOne (C.idThree Y) e.inv
  let lXInv : C.Three X (C.compTwoOne (C.idTwo f) X) :=
    eqToHom (C.twoOneIdLeft X).symm
  let eInvX : C.Three (C.compTwoOne (C.idTwo f) X)
      (C.compTwoOne E X) :=
    C.compThreeOne e.inv (C.idThree X)
  let η23₁ : C.Three (C.compTwoOne E Y) Y :=
    C.compThreeTwo eY lY
  let η23₂ : C.Three (C.compTwoOne X E) X :=
    C.compThreeTwo Xe rX
  let η34₁ : C.Three Y (C.compTwoOne Y E) :=
    C.compThreeTwo rYInv YeInv
  let η34₂ : C.Three X (C.compTwoOne E X) :=
    C.compThreeTwo lXInv eInvX
  let η23 : p0 ≫ p1 ⟶ (Y, X) := CategoryTheory.Prod.mkHom
    η23₁ η23₂
  let η34 : (Y, X) ⟶ p0' ≫ p1' := CategoryTheory.Prod.mkHom
    η34₁ η34₂
  conjugationWord d
    (H.map p0) (H.map p1) (H.map p0') (H.map p1')
    ((H.mapComp p0 p1).inv ≫
      (H.map₂ η23 ≫
        (H.map₂ η34 ≫ (H.mapComp p0' p1').hom)))

/-- Bundled strict two-by-two middle before inverse conjugation. -/
noncomputable def strictConjugatedInterchangeMiddleIso
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (E X Y : C.Two f f) (e : E ≅ C.idTwo f) :=
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let H := TricategoryStruct.comp' (B := T)
    (a := aT) (b := aT) (c := aT)
  let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
  let p0 : p ⟶ p := (E, X)
  let p1 : p ⟶ p := (Y, E)
  let p0' : p ⟶ p := (Y, E)
  let p1' : p ⟶ p := (E, X)
  let eta23_1 := Bicategory.whiskerRightIso
      (B := C.One a a) e Y ≪≫
    Bicategory.leftUnitor (B := C.One a a) Y
  let eta23_2 := Bicategory.whiskerLeftIso
      (B := C.One a a) X e ≪≫
    Bicategory.rightUnitor (B := C.One a a) X
  let eta34_1 := (Bicategory.rightUnitor
      (B := C.One a a) Y).symm ≪≫
    Bicategory.whiskerLeftIso (B := C.One a a) Y e.symm
  let eta34_2 := (Bicategory.leftUnitor
      (B := C.One a a) X).symm ≪≫
    Bicategory.whiskerRightIso (B := C.One a a) e.symm X
  let eta23 := Iso.prod eta23_1 eta23_2
  let eta34 := Iso.prod eta34_1 eta34_2
  (H.mapComp p0 p1).symm ≪≫
    (H.map₂Iso eta23 ≪≫
      (H.map₂Iso eta34 ≪≫ H.mapComp p0' p1'))

/-- Hom projection of the bundled strict two-by-two middle. -/
theorem strictConjugatedInterchangeMiddleIso_hom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (E X Y : C.Two f f) (e : E ≅ C.idTwo f) :
    let T := StrictThreeCategory.AsTricategory C
    let aT : T := a
    let H := TricategoryStruct.comp' (B := T)
      (a := aT) (b := aT) (c := aT)
    let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
    let p0 : p ⟶ p := (E, X)
    let p1 : p ⟶ p := (Y, E)
    let p0' : p ⟶ p := (Y, E)
    let p1' : p ⟶ p := (E, X)
    (strictConjugatedInterchangeMiddleIso C E X Y e).hom =
      let eY := C.compThreeOne e.hom (C.idThree Y)
      let lY := eqToHom (C.twoOneIdLeft Y)
      let Xe := C.compThreeOne (C.idThree X) e.hom
      let rX := eqToHom (C.twoOneIdRight X)
      let rYInv := eqToHom (C.twoOneIdRight Y).symm
      let YeInv := C.compThreeOne (C.idThree Y) e.inv
      let lXInv := eqToHom (C.twoOneIdLeft X).symm
      let eInvX := C.compThreeOne e.inv (C.idThree X)
      let eta23 := CategoryTheory.Prod.mkHom
        (C.compThreeTwo eY lY) (C.compThreeTwo Xe rX)
      let eta34 := CategoryTheory.Prod.mkHom
        (C.compThreeTwo rYInv YeInv) (C.compThreeTwo lXInv eInvX)
      (H.mapComp p0 p1).inv ≫
        (H.map₂ eta23 ≫
          (H.map₂ eta34 ≫ (H.mapComp p0' p1').hom)) := by
  rfl

/-- Bundled complete pure strict conjugated-interchange word. -/
noncomputable def strictConjugatedInterchangeWordIso
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (d : (C.idOne a : C.One a a) ≌ C.compOne f f)
    (E X Y : C.Two f f) (e : E ≅ C.idTwo f) :=
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let H := TricategoryStruct.comp' (B := T)
    (a := aT) (b := aT) (c := aT)
  let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
  let p0 : p ⟶ p := (E, X)
  let p1 : p ⟶ p := (Y, E)
  let p0' : p ⟶ p := (Y, E)
  let p1' : p ⟶ p := (E, X)
  conjugationWordIso d
    (H.map p0) (H.map p1) (H.map p0') (H.map p1')
    (strictConjugatedInterchangeMiddleIso C E X Y e)

/-- Hom projection of the bundled pure strict word. -/
theorem strictConjugatedInterchangeWordIso_hom
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (d : (C.idOne a : C.One a a) ≌ C.compOne f f)
    (E X Y : C.Two f f) (e : E ≅ C.idTwo f) :
    (strictConjugatedInterchangeWordIso C d E X Y e).hom =
      strictConjugatedInterchangeWord C d E X Y e := by
  unfold strictConjugatedInterchangeWordIso
    strictConjugatedInterchangeWord
  dsimp only
  exact (conjugationWordIso_hom d _ _ _ _
    (strictConjugatedInterchangeMiddleIso C E X Y e)).trans
      (congrArg (conjugationWord d _ _ _ _)
        (strictConjugatedInterchangeMiddleIso_hom C E X Y e))

/-- Structural middle interchange with the padding cell fixed to the strict unit. -/
def strictUnitInterchangeMiddle
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a} (X Y : C.Two f f) :=
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let H := TricategoryStruct.comp' (B := T)
    (a := aT) (b := aT) (c := aT)
  let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
  letI : MonoidalCategory (p ⟶ p) := instMonoidalCategoryHom p
  let I := C.idTwo f
  let p0 : p ⟶ p := (I, X)
  let p1 : p ⟶ p := (Y, I)
  let η23 : p0 ≫ p1 ⟶ (Y, X) := CategoryTheory.Prod.mkHom
    (Bicategory.leftUnitor (B := C.One a a) Y).hom
    (Bicategory.rightUnitor (B := C.One a a) X).hom
  let η34 : (Y, X) ⟶ p1 ≫ p0 := CategoryTheory.Prod.mkHom
    (Bicategory.rightUnitor (B := C.One a a) Y).inv
    (Bicategory.leftUnitor (B := C.One a a) X).inv
  (H.mapComp p0 p1).inv ≫
    (H.map₂ η23 ≫
      (H.map₂ η34 ≫ (H.mapComp p1 p0).hom))

/-- The unit-padded strict word has the structural middle as its conjugation core. -/
theorem strictConjugatedInterchangeWord_unit_eq_conjugationWord
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (d : (C.idOne a : C.One a a) ≌ C.compOne f f)
    (X Y : C.Two f f) :
    strictConjugatedInterchangeWord C d (C.idTwo f) X Y
        (Iso.refl _) =
      let T := StrictThreeCategory.AsTricategory C
      let aT : T := a
      let H := TricategoryStruct.comp' (B := T)
        (a := aT) (b := aT) (c := aT)
      let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
      let q0 : p ⟶ p := (C.idTwo f, X)
      let q1 : p ⟶ p := (Y, C.idTwo f)
      conjugationWord d
        (H.map q0) (H.map q1) (H.map q1) (H.map q0)
        (strictUnitInterchangeMiddle C X Y) := by
  dsimp only
  unfold strictConjugatedInterchangeWord
  dsimp only [strictUnitInterchangeMiddle,
    Bicategory.leftUnitor, Bicategory.rightUnitor,
    StrictThreeCategory.homBicategory,
    StrictThreeCategory.homTwoCategory,
    CategoryStruct.comp, eqToIso]
  simp only [Iso.refl_hom, Iso.refl_inv,
    CategoryStruct.id, C.threeOneId, C.threeTwoIdLeft]
  rw [C.threeTwoIdRight]
  rw [C.threeTwoIdRight]
  rfl

/-- Braiding naturality cancels conjugating component Isos in the strict identity end. -/
theorem identityEndBraidingMor_iso_conjugation
    (C : StrictThreeCategory.{uC, vC, wC, xC}) {a : C.Obj}
    {X X' Y Y' : StrictThreeCategory.identityEndCarrier C a}
    (i : X ≅ X') (j : Y ≅ Y') :
    (MonoidalCategory.tensorIso i j).hom ≫
        (StrictThreeCategory.identityEndBraidingMor C a X' Y' ≫
          (MonoidalCategory.tensorIso j i).inv) =
      StrictThreeCategory.identityEndBraidingMor C a X Y := by
  change (MonoidalCategory.tensorIso i j).hom ≫
      ((β_ X' Y').hom ≫ (MonoidalCategory.tensorIso j i).inv) =
    (β_ X Y).hom
  have h := BraidedCategory.braiding_naturality i.hom j.hom
  have h' := congrArg
    (fun q => q ≫ (MonoidalCategory.tensorIso j i).inv) h
  simpa only [MonoidalCategory.tensorIso_hom,
    MonoidalCategory.tensorIso_inv,
    Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom,
    Iso.hom_inv_id,
    MonoidalCategory.id_tensorHom_id,
    Category.comp_id] using h'

/-- Whole-Iso form of strict identity-end braiding naturality under two
component Isos. -/
theorem identityEndBraiding_iso_conjugation
    (C : StrictThreeCategory.{uC, vC, wC, xC}) {a : C.Obj}
    {X X' Y Y' : StrictThreeCategory.identityEndCarrier C a}
    (i : X ≅ X') (j : Y ≅ Y') :
    MonoidalCategory.tensorIso i j ≪≫
        (StrictThreeCategory.identityEndBraiding C a X' Y' ≪≫
          (MonoidalCategory.tensorIso j i).symm) =
      StrictThreeCategory.identityEndBraiding C a X Y := by
  apply Iso.ext
  simpa only [Iso.trans_hom, Iso.symm_hom,
    StrictThreeCategory.identityEndBraidingMor] using
    identityEndBraidingMor_iso_conjugation C i j

/-- Factor the general strict word through the unit-padded strict word. -/
theorem strictConjugatedInterchangeWord_factor_unit
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (d : (C.idOne a : C.One a a) ≌ C.compOne f f)
    (E X Y : C.Two f f) (e : E ≅ C.idTwo f) :
    let T := StrictThreeCategory.AsTricategory C
    let aT : T := a
    let H := TricategoryStruct.comp' (B := T)
      (a := aT) (b := aT) (c := aT)
    let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
    let I := C.idTwo f
    let s0 := Iso.prod e (Iso.refl X)
    let s1 := Iso.prod (Iso.refl Y) e
    let EH := H.toPrelaxFunctor.mapFunctor p p
    let J := Bicategory.EndConjugation.invConjugationFunctor d
    let i := J.mapIso (EH.mapIso s0)
    let j := J.mapIso (EH.mapIso s1)
    strictConjugatedInterchangeWord C d E X Y e =
      (MonoidalCategory.tensorIso i j).hom ≫
        (strictConjugatedInterchangeWord C d I X Y (Iso.refl _) ≫
          (MonoidalCategory.tensorIso j i).inv) := by
  dsimp only
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let H := TricategoryStruct.comp' (B := T)
    (a := aT) (b := aT) (c := aT)
  let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
  let _ : MonoidalCategory (p ⟶ p) := instMonoidalCategoryHom p
  let I := C.idTwo f
  let p0 : p ⟶ p := (E, X)
  let p1 : p ⟶ p := (Y, E)
  let q0 : p ⟶ p := (I, X)
  let q1 : p ⟶ p := (Y, I)
  let s0 := Iso.prod e (Iso.refl X)
  let s1 := Iso.prod (Iso.refl Y) e
  let EH := H.toPrelaxFunctor.mapFunctor p p
  let J := Bicategory.EndConjugation.invConjugationFunctor d
  let iU := EH.mapIso s0
  let iV := EH.mapIso s1
  let i := J.mapIso iU
  let j := J.mapIso iV
  let eY : C.Three (C.compTwoOne E Y)
      (C.compTwoOne I Y) :=
    C.compThreeOne e.hom (C.idThree Y)
  let lY : C.Three (C.compTwoOne I Y) Y :=
    eqToHom (C.twoOneIdLeft Y)
  let Xe : C.Three (C.compTwoOne X E)
      (C.compTwoOne X I) :=
    C.compThreeOne (C.idThree X) e.hom
  let rX : C.Three (C.compTwoOne X I) X :=
    eqToHom (C.twoOneIdRight X)
  let rYInv : C.Three Y (C.compTwoOne Y I) :=
    eqToHom (C.twoOneIdRight Y).symm
  let YeInv : C.Three (C.compTwoOne Y I)
      (C.compTwoOne Y E) :=
    C.compThreeOne (C.idThree Y) e.inv
  let lXInv : C.Three X (C.compTwoOne I X) :=
    eqToHom (C.twoOneIdLeft X).symm
  let eInvX : C.Three (C.compTwoOne I X)
      (C.compTwoOne E X) :=
    C.compThreeOne e.inv (C.idThree X)
  let η23 : p0 ≫ p1 ⟶ (Y, X) := CategoryTheory.Prod.mkHom
    (C.compThreeTwo eY lY)
    (C.compThreeTwo Xe rX)
  let η34 : (Y, X) ⟶ p1 ≫ p0 := CategoryTheory.Prod.mkHom
    (C.compThreeTwo rYInv YeInv)
    (C.compThreeTwo lXInv eInvX)
  let θ23 : q0 ≫ q1 ⟶ (Y, X) := CategoryTheory.Prod.mkHom
    (Bicategory.leftUnitor (B := C.One a a) Y).hom
    (Bicategory.rightUnitor (B := C.One a a) X).hom
  let θ34 : (Y, X) ⟶ q1 ≫ q0 := CategoryTheory.Prod.mkHom
    (Bicategory.rightUnitor (B := C.One a a) Y).inv
    (Bicategory.leftUnitor (B := C.One a a) X).inv
  let η := η23 ≫ η34
  let θ := θ23 ≫ θ34
  let s : p0 ≫ p1 ≅ q0 ≫ q1 := by
    exact MonoidalCategory.tensorIso s0 s1
  let t : p1 ≫ p0 ≅ q1 ≫ q0 := by
    exact MonoidalCategory.tensorIso s1 s0
  have hs1 : s.hom.1 = eY := by
    dsimp only [s]
    rw [Bicategory.tensorIso_eq_twoFactorComparisonIso]
    simp only [Bicategory.twoFactorComparisonIso_hom]
    dsimp only [s0, s1, eY]
    change C.compThreeTwo eY
      (C.compThreeOne (C.idThree I) (C.idThree Y)) = eY
    rw [C.threeOneId, C.threeTwoIdRight]
  have hs2 : s.hom.2 = Xe := by
    dsimp only [s]
    rw [Bicategory.tensorIso_eq_twoFactorComparisonIso]
    simp only [Bicategory.twoFactorComparisonIso_hom]
    dsimp only [s0, s1, Xe]
    change C.compThreeTwo
      (C.compThreeOne (C.idThree X) (C.idThree E)) Xe = Xe
    rw [C.threeOneId, C.threeTwoIdLeft]
  have ht1 : t.inv.1 = YeInv := by
    dsimp only [t]
    rw [Bicategory.tensorIso_eq_twoFactorComparisonIso]
    simp only [Bicategory.twoFactorComparisonIso_inv]
    dsimp only [s0, s1, YeInv]
    change C.compThreeTwo YeInv
      (C.compThreeOne (C.idThree Y) (C.idThree E)) = YeInv
    rw [C.threeOneId, C.threeTwoIdRight]
  have ht2 : t.inv.2 = eInvX := by
    dsimp only [t]
    rw [Bicategory.tensorIso_eq_twoFactorComparisonIso]
    simp only [Bicategory.twoFactorComparisonIso_inv]
    dsimp only [s0, s1, eInvX]
    change C.compThreeTwo
      (C.compThreeOne (C.idThree I) (C.idThree X)) eInvX = eInvX
    rw [C.threeOneId, C.threeTwoIdLeft]
  have hEtaFactor : η = s.hom ≫ (θ ≫ t.inv) := by
    apply CategoryTheory.Prod.hom_ext
    · set_option backward.isDefEq.respectTransparency false in
      set_option backward.isDefEq.respectTransparency.types false in
        change (η23.1 ≫ η34.1) =
          s.hom.1 ≫ ((θ23.1 ≫ θ34.1) ≫ t.inv.1)
        rw [hs1, ht1]
        dsimp only [η23, η34, θ23, θ34,
          eY, lY, rYInv, YeInv,
          Bicategory.leftUnitor, Bicategory.rightUnitor,
          StrictThreeCategory.homBicategory,
          StrictThreeCategory.homTwoCategory,
          CategoryStruct.comp, eqToIso]
        have hAssoc :
            C.compThreeTwo (C.compThreeTwo eY lY)
                (C.compThreeTwo rYInv YeInv) =
              C.compThreeTwo eY
                (C.compThreeTwo (C.compThreeTwo lY rYInv) YeInv) := by
          calc
            _ = C.compThreeTwo eY
                (C.compThreeTwo lY (C.compThreeTwo rYInv YeInv)) :=
              C.threeTwoAssoc eY lY (C.compThreeTwo rYInv YeInv)
            _ = C.compThreeTwo eY
                (C.compThreeTwo (C.compThreeTwo lY rYInv) YeInv) :=
              congrArg (fun k => C.compThreeTwo eY k)
                (C.threeTwoAssoc lY rYInv YeInv).symm
        change C.compThreeTwo
            (C.compThreeTwo eY lY)
              (C.compThreeTwo rYInv YeInv) =
          C.compThreeTwo eY
            (C.compThreeTwo (C.compThreeTwo lY rYInv) YeInv)
        exact hAssoc
    · set_option backward.isDefEq.respectTransparency false in
      set_option backward.isDefEq.respectTransparency.types false in
        change (η23.2 ≫ η34.2) =
          s.hom.2 ≫ ((θ23.2 ≫ θ34.2) ≫ t.inv.2)
        rw [hs2, ht2]
        dsimp only [η23, η34, θ23, θ34,
          Xe, rX, lXInv, eInvX,
          Bicategory.leftUnitor, Bicategory.rightUnitor,
          StrictThreeCategory.homBicategory,
          StrictThreeCategory.homTwoCategory,
          CategoryStruct.comp, eqToIso]
        have hAssoc :
            C.compThreeTwo (C.compThreeTwo Xe rX)
                (C.compThreeTwo lXInv eInvX) =
              C.compThreeTwo Xe
                (C.compThreeTwo (C.compThreeTwo rX lXInv) eInvX) := by
          calc
            _ = C.compThreeTwo Xe
                (C.compThreeTwo rX (C.compThreeTwo lXInv eInvX)) :=
              C.threeTwoAssoc Xe rX (C.compThreeTwo lXInv eInvX)
            _ = C.compThreeTwo Xe
                (C.compThreeTwo (C.compThreeTwo rX lXInv) eInvX) :=
              congrArg (fun k => C.compThreeTwo Xe k)
                (C.threeTwoAssoc rX lXInv eInvX).symm
        change C.compThreeTwo
            (C.compThreeTwo Xe rX)
              (C.compThreeTwo lXInv eInvX) =
          C.compThreeTwo Xe
            (C.compThreeTwo (C.compThreeTwo rX lXInv) eInvX)
        exact hAssoc
  have hEta : s.hom ≫ θ = η ≫ t.hom := by
    rw [hEtaFactor]
    simp only [Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  let φ := (H.mapComp p0 p1).inv ≫
    (H.map₂ η23 ≫ (H.map₂ η34 ≫ (H.mapComp p1 p0).hom))
  let ψ := strictUnitInterchangeMiddle C X Y
  let _ : EH.Monoidal := Pseudofunctor.endMapMonoidal H p
  let si := MonoidalCategory.tensorIso iU iV
  let ti := MonoidalCategory.tensorIso iV iU
  have hμ := Functor.LaxMonoidal.μ_natural EH s0.hom s1.hom
  have hδ := (Functor.OplaxMonoidal.δ_natural EH
    s1.hom s0.hom).symm
  have hμRaw :
      (EH.map s0.hom ⊗ₘ EH.map s1.hom) ≫
          (H.mapComp q0 q1).inv =
        (H.mapComp p0 p1).inv ≫ H.map₂ s.hom := by
    exact hμ
  have hδRaw : H.map₂ t.hom ≫ (H.mapComp q1 q0).hom =
      (H.mapComp p1 p0).hom ≫
        (EH.map s1.hom ⊗ₘ EH.map s0.hom) := by
    exact hδ
  have hφ : φ = (H.mapComp p0 p1).inv ≫
      (H.map₂ η ≫ (H.mapComp p1 p0).hom) := by
    dsimp only [φ, η]
    rw [H.toPrelaxFunctor.map₂_comp]
    simp only [Category.assoc]
  have hψ : ψ = (H.mapComp q0 q1).inv ≫
      (H.map₂ θ ≫ (H.mapComp q1 q0).hom) := by
    set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      dsimp only [ψ, strictUnitInterchangeMiddle, θ]
      rw [H.toPrelaxFunctor.map₂_comp]
      simp only [Category.assoc]
      rfl
  have hMiddle : si.hom ≫ ψ = φ ≫ ti.hom := by
    set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      rw [hψ, hφ]
      dsimp only [si, ti, iU, iV]
      simp only [MonoidalCategory.tensorIso_hom,
        Functor.mapIso_hom]
      simp only [Category.assoc]
      rw [reassoc_of% hμRaw]
      rw [← H.toPrelaxFunctor.map₂_comp_assoc]
      rw [hEta]
      rw [H.toPrelaxFunctor.map₂_comp_assoc]
      rw [hδRaw]
  have hGeneral :
      strictConjugatedInterchangeWord C d E X Y e =
        conjugationWord d
          (H.map p0) (H.map p1) (H.map p1) (H.map p0) φ := by
    rfl
  have hBase :
      strictConjugatedInterchangeWord C d I X Y (Iso.refl I) =
        conjugationWord d
          (H.map q0) (H.map q1) (H.map q1) (H.map q0) ψ := by
    exact strictConjugatedInterchangeWord_unit_eq_conjugationWord C d X Y
  rw [hGeneral]
  rw [hBase]
  change conjugationWord d
      (H.map p0) (H.map p1) (H.map p1) (H.map p0) φ =
    (MonoidalCategory.tensorIso i j).hom ≫
      (conjugationWord d
          (H.map q0) (H.map q1) (H.map q1) (H.map q0) ψ ≫
        (MonoidalCategory.tensorIso j i).inv)
  exact conjugationWord_iso_naturality d
    iU iV iV iU φ ψ hMiddle

/-- Whole-Iso form of the reduction from general padding to strict-unit
padding. -/
theorem strictConjugatedInterchangeWordIso_factor_unit
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (d : (C.idOne a : C.One a a) ≌ C.compOne f f)
    (E X Y : C.Two f f) (e : E ≅ C.idTwo f) :
    let T := StrictThreeCategory.AsTricategory C
    let aT : T := a
    let H := TricategoryStruct.comp' (B := T)
      (a := aT) (b := aT) (c := aT)
    let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
    let I := C.idTwo f
    let s0 := Iso.prod e (Iso.refl X)
    let s1 := Iso.prod (Iso.refl Y) e
    let EH := H.toPrelaxFunctor.mapFunctor p p
    let J := Bicategory.EndConjugation.invConjugationFunctor d
    let i := J.mapIso (EH.mapIso s0)
    let j := J.mapIso (EH.mapIso s1)
    strictConjugatedInterchangeWordIso C d E X Y e =
      MonoidalCategory.tensorIso i j ≪≫
        (strictConjugatedInterchangeWordIso C d I X Y (Iso.refl I) ≪≫
          (MonoidalCategory.tensorIso j i).symm) := by
  dsimp only
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let H := TricategoryStruct.comp' (B := T)
    (a := aT) (b := aT) (c := aT)
  let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
  let I := C.idTwo f
  let s0 := Iso.prod e (Iso.refl X)
  let s1 := Iso.prod (Iso.refl Y) e
  let EH := H.toPrelaxFunctor.mapFunctor p p
  let J := Bicategory.EndConjugation.invConjugationFunctor d
  let i := J.mapIso (EH.mapIso s0)
  let j := J.mapIso (EH.mapIso s1)
  apply Iso.ext
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    change strictConjugatedInterchangeWord C d E X Y e =
      (MonoidalCategory.tensorIso i j).hom ≫
        (strictConjugatedInterchangeWord C d I X Y (Iso.refl I) ≫
          (MonoidalCategory.tensorIso j i).inv)
    exact strictConjugatedInterchangeWord_factor_unit C d E X Y e

/-- The general padded strict word Iso is the canonical braiding once the
strict-unit padded word Iso is. -/
theorem strictConjugatedInterchangeWordIso_eq_braiding_of_unit
    (C : StrictThreeCategory.{uC, vC, wC, xC})
    {a : C.Obj} {f : C.One a a}
    (d : (C.idOne a : C.One a a) ≌ C.compOne f f)
    (E X Y : C.Two f f) (e : E ≅ C.idTwo f)
    (hUnit :
      let T := StrictThreeCategory.AsTricategory C
      let aT : T := a
      let H := TricategoryStruct.comp' (B := T)
        (a := aT) (b := aT) (c := aT)
      let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
      let q0 : p ⟶ p := (C.idTwo f, X)
      let q1 : p ⟶ p := (Y, C.idTwo f)
      let J := Bicategory.EndConjugation.invConjugationFunctor d
      strictConjugatedInterchangeWordIso C d
          (C.idTwo f) X Y (Iso.refl _) =
        StrictThreeCategory.identityEndBraiding C a
          (J.obj (H.map q0)) (J.obj (H.map q1))) :
    let T := StrictThreeCategory.AsTricategory C
    let aT : T := a
    let H := TricategoryStruct.comp' (B := T)
      (a := aT) (b := aT) (c := aT)
    let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
    let p0 : p ⟶ p := (E, X)
    let p1 : p ⟶ p := (Y, E)
    let J := Bicategory.EndConjugation.invConjugationFunctor d
    strictConjugatedInterchangeWordIso C d E X Y e =
      StrictThreeCategory.identityEndBraiding C a
        (J.obj (H.map p0)) (J.obj (H.map p1)) := by
  dsimp only at hUnit ⊢
  let T := StrictThreeCategory.AsTricategory C
  let aT : T := a
  let H := TricategoryStruct.comp' (B := T)
    (a := aT) (b := aT) (c := aT)
  let p : (aT ⟶ aT) × (aT ⟶ aT) := (f, f)
  let I := C.idTwo f
  let p0 : p ⟶ p := (E, X)
  let p1 : p ⟶ p := (Y, E)
  let q0 : p ⟶ p := (I, X)
  let q1 : p ⟶ p := (Y, I)
  let s0 := Iso.prod e (Iso.refl X)
  let s1 := Iso.prod (Iso.refl Y) e
  let EH := H.toPrelaxFunctor.mapFunctor p p
  let J := Bicategory.EndConjugation.invConjugationFunctor d
  let i := J.mapIso (EH.mapIso s0)
  let j := J.mapIso (EH.mapIso s1)
  rw [strictConjugatedInterchangeWordIso_factor_unit
    C d E X Y e]
  rw [hUnit]
  exact identityEndBraiding_iso_conjugation C i j

end CategoryTheory.StrictThreeCategory
