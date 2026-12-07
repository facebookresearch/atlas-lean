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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Reflection.Image
import Batteries.Tactic.Lint

/-!
# External semantic consumers of quasi-inverse reflection image

Anonymous clients for the ten public semantic declarations owned by
`Pseudofunctor.Equivalence.Reflection.Image`.  This file deliberately imports
the owner rather than reproducing any of its implementation.
-/

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wD vD uD wC vC uC wE vE uE

variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {E : Type uE} [Bicategory.{wE, vE} E]

/-- Pin the native category of modifications for the raw whole-Iso clients
below.  This is the same native instance used by endpoint-transport clients. -/
local instance rawStrongTransHomCategory
    {F G : D ⥤ᵖ E} :
    Category (Pseudofunctor.StrongTrans F G) :=
  Pseudofunctor.StrongTrans.homCategory

section SemanticClients

variable (L : C ⥤ᵖ E) (Q : L.QuasiInverse)

-- The selected automorphism exposes both chosen unit/counit component words.
example (c : C) :
    (Pseudofunctor.QuasiInverse.reflectionAutomorphism L Q).hom.app c =
      L.map (Q.unitEquiv.inv.app c) ≫
        Q.counitEquiv.hom.app (L.obj c) :=
  Pseudofunctor.QuasiInverse.reflectionAutomorphism_hom_app L Q c

example (c : C) :
    (Pseudofunctor.QuasiInverse.reflectionAutomorphism L Q).inv.app c =
      Q.counitEquiv.inv.app (L.obj c) ≫
        L.map (Q.unitEquiv.hom.app c) :=
  Pseudofunctor.QuasiInverse.reflectionAutomorphism_inv_app L Q c

-- The generic conjugation result is consumable at the whole ModIso level.
example {K0 K1 : D ⥤ᵖ C}
    (A : Bicategory.Equivalence L L) (xi : K0 ⟶ K1) :
    let T := Pseudofunctor.pfWhiskerRight xi L
    let E0 := Pseudofunctor.equivPfWhiskerLeft K0 A
    let E1 := Pseudofunctor.equivPfWhiskerLeft K1 A
    ((E0.inv ≫ T) ≫ E1.hom) ≅ T :=
  Pseudofunctor.endoEquivalenceConjugationIso A xi

-- Its public app theorem retains the actual point equivalences and square.
example {K0 K1 : D ⥤ᵖ C}
    (A : Bicategory.Equivalence L L) (xi : K0 ⟶ K1) (d : D) :
    Pseudofunctor.modIsoApp
        (Pseudofunctor.endoEquivalenceConjugationIso A xi) d =
      let A0 := Bicategory.Equivalence.appEquiv A (K0.obj d)
      let A1 := Bicategory.Equivalence.appEquiv A (K1.obj d)
      let t := L.map (xi.app d)
      let squareApp := A.hom.naturality (xi.app d)
      α_ A0.inv t A1.hom ≪≫
        (A0.toSpecified.bendL squareApp.symm).symm :=
  Pseudofunctor.endoEquivalenceConjugationIso_app A xi d

-- Independent K0/K1 and a supplied equivalence exercise the non-reflexive path.
example {K0 K1 : D ⥤ᵖ C}
    (tau : Bicategory.Equivalence (K0.comp L) (K1.comp L)) :
    let xi :=
      (Pseudofunctor.QuasiInverse.reflectEquivalence L Q tau).hom
    let M := Pseudofunctor.pfWhiskerRight xi L
    let A := Pseudofunctor.QuasiInverse.reflectionAutomorphism L Q
    let A0 := Pseudofunctor.equivPfWhiskerLeft K0 A
    let A1 := Pseudofunctor.equivPfWhiskerLeft K1 A
    M ≅ (A0.hom ≫ tau.hom) ≫ A1.inv :=
  Pseudofunctor.QuasiInverse.reflectionConjugationIso L Q tau

-- The final whole comparison is usable directly.
example {K0 K1 : D ⥤ᵖ C}
    (tau : Bicategory.Equivalence (K0.comp L) (K1.comp L)) :
    Pseudofunctor.pfWhiskerRight
        (Pseudofunctor.QuasiInverse.reflectEquivalence L Q tau).hom L ≅
      tau.hom :=
  Pseudofunctor.QuasiInverse.reflectEquivalenceHomImageModIso L Q tau

-- Its hom and inverse inhabit the pinned native modification category.
example {K0 K1 : D ⥤ᵖ C}
    (tau : Bicategory.Equivalence (K0.comp L) (K1.comp L)) :
    Pseudofunctor.pfWhiskerRight
        (Pseudofunctor.QuasiInverse.reflectEquivalence L Q tau).hom L ⟶
      tau.hom :=
  (Pseudofunctor.QuasiInverse.reflectEquivalenceHomImageModIso L Q tau).hom

example {K0 K1 : D ⥤ᵖ C}
    (tau : Bicategory.Equivalence (K0.comp L) (K1.comp L)) :
    tau.hom ⟶
      Pseudofunctor.pfWhiskerRight
        (Pseudofunctor.QuasiInverse.reflectEquivalence L Q tau).hom L :=
  (Pseudofunctor.QuasiInverse.reflectEquivalenceHomImageModIso L Q tau).inv

-- A downstream whole Iso can be pasted without exposing provider internals.
example {K0 K1 : D ⥤ᵖ C}
    (tau : Bicategory.Equivalence (K0.comp L) (K1.comp L))
    {theta : Pseudofunctor.StrongTrans (K0.comp L) (K1.comp L)}
    (post : tau.hom ≅ theta) :
    Pseudofunctor.pfWhiskerRight
        (Pseudofunctor.QuasiInverse.reflectEquivalence L Q tau).hom L ≅
      theta :=
  Pseudofunctor.QuasiInverse.reflectEquivalenceHomImageModIso L Q tau ≪≫ post

-- The final value has the ordinary Iso inverse law, not merely matching types.
example {K0 K1 : D ⥤ᵖ C}
    (tau : Bicategory.Equivalence (K0.comp L) (K1.comp L)) :
    (Pseudofunctor.QuasiInverse.reflectEquivalenceHomImageModIso L Q tau).hom ≫
        (Pseudofunctor.QuasiInverse.reflectEquivalenceHomImageModIso L Q tau).inv =
      𝟙 (Pseudofunctor.pfWhiskerRight
        (Pseudofunctor.QuasiInverse.reflectEquivalence L Q tau).hom L) :=
  Iso.hom_inv_id _

-- The right bookend is usable with the actual selected Q, without a middle tau.
example (K : D ⥤ᵖ C) :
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
    let rightCapRaw := Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.compCompIdInv T1) E1.inv
    let rightCapLeft : Pseudofunctor.StrongTrans T1 S1l := by
      rw [h1]
      exact rightCapRaw
    let A := Pseudofunctor.QuasiInverse.reflectionAutomorphism L Q
    let A1 := Pseudofunctor.equivPfWhiskerLeft K A
    @Iso (Pseudofunctor.StrongTrans T1 T1)
      (Pseudofunctor.StrongTrans.homCategory)
      (Pseudofunctor.StrongTrans.vcomp rightCapLeft R1) A1.inv :=
  Pseudofunctor.QuasiInverse.reflectionRightOuterIso L Q K

-- The left bookend likewise exposes the actual unit/counit restrictions.
example (K : D ⥤ᵖ C) :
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
    let leftCapRaw := Pseudofunctor.StrongTrans.vcomp
      E0.hom (Pseudofunctor.compCompIdHom T0)
    let leftCapLeft : Pseudofunctor.StrongTrans S0l T0 := by
      rw [h0]
      exact leftCapRaw
    let A := Pseudofunctor.QuasiInverse.reflectionAutomorphism L Q
    let A0 := Pseudofunctor.equivPfWhiskerLeft K A
    @Iso (Pseudofunctor.StrongTrans T0 T0)
      (Pseudofunctor.StrongTrans.homCategory)
      (Pseudofunctor.StrongTrans.vcomp R0 leftCapLeft) A0.hom :=
  Pseudofunctor.QuasiInverse.reflectionLeftOuterIso L Q K

end SemanticClients

section GeneralMiddleClient

-- No quasi-inverse unit or invertibility of t is needed for the middle comparison.
example (I : E ⥤ᵖ C) (L : C ⥤ᵖ E)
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
    let leftCapRaw := Pseudofunctor.StrongTrans.vcomp
      E0.hom (Pseudofunctor.compCompIdHom T0)
    let leftCapLeft : Pseudofunctor.StrongTrans S0l T0 := by
      rw [h0]
      exact leftCapRaw
    let rightCapRaw := Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.compCompIdInv T1) E1.inv
    let rightCapLeft : Pseudofunctor.StrongTrans T1 S1l := by
      rw [h1]
      exact rightCapRaw
    @Iso (Pseudofunctor.StrongTrans S0l S1l)
      (Pseudofunctor.StrongTrans.homCategory)
      RM
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp leftCapLeft t) rightCapLeft) :=
  Pseudofunctor.middleReplacementIso I L V t

end GeneralMiddleClient


#check @Pseudofunctor.endoEquivalenceConjugationIso
#check @Pseudofunctor.endoEquivalenceConjugationIso_app
#check @Pseudofunctor.QuasiInverse.reflectionAutomorphism
#check @Pseudofunctor.QuasiInverse.reflectionAutomorphism_hom_app
#check @Pseudofunctor.QuasiInverse.reflectionAutomorphism_inv_app
#check @Pseudofunctor.QuasiInverse.reflectionConjugationIso
#check @Pseudofunctor.QuasiInverse.reflectEquivalenceHomImageModIso
#check @Pseudofunctor.QuasiInverse.reflectionRightOuterIso
#check @Pseudofunctor.QuasiInverse.reflectionLeftOuterIso
#check @Pseudofunctor.middleReplacementIso

#print axioms Pseudofunctor.endoEquivalenceConjugationIso
#print axioms Pseudofunctor.endoEquivalenceConjugationIso_app
#print axioms Pseudofunctor.QuasiInverse.reflectionAutomorphism
#print axioms Pseudofunctor.QuasiInverse.reflectionAutomorphism_hom_app
#print axioms Pseudofunctor.QuasiInverse.reflectionAutomorphism_inv_app
#print axioms Pseudofunctor.QuasiInverse.reflectionConjugationIso
#print axioms Pseudofunctor.QuasiInverse.reflectEquivalenceHomImageModIso
#print axioms Pseudofunctor.QuasiInverse.reflectionRightOuterIso
#print axioms Pseudofunctor.QuasiInverse.reflectionLeftOuterIso
#print axioms Pseudofunctor.middleReplacementIso

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``Pseudofunctor.endoEquivalenceConjugationIso,
    ``Pseudofunctor.endoEquivalenceConjugationIso_app,
    ``Pseudofunctor.QuasiInverse.reflectionAutomorphism,
    ``Pseudofunctor.QuasiInverse.reflectionAutomorphism_hom_app,
    ``Pseudofunctor.QuasiInverse.reflectionAutomorphism_inv_app,
    ``Pseudofunctor.QuasiInverse.reflectionConjugationIso,
    ``Pseudofunctor.QuasiInverse.reflectEquivalenceHomImageModIso,
    ``Pseudofunctor.QuasiInverse.reflectionRightOuterIso,
    ``Pseudofunctor.QuasiInverse.reflectionLeftOuterIso,
    ``Pseudofunctor.middleReplacementIso]
  if declarations.size != 10 || declarations.toList.eraseDups.length != 10 then
    throwError "reflection image semantic consumer audit requires ten distinct names"
  for declarationName in declarations do
    let axioms ← Lean.collectAxioms declarationName
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"reflection image semantic consumer audit: names={declarations.size}"

end CategoryTheory
