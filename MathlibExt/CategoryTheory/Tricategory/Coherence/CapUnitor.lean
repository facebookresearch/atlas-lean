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

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.UnderlyingGraph
public import MathlibExt.CategoryTheory.Tricategory.Adjunction.Conjugate

/-!
# Native cap and unitor terminal comparisons

Arbitrary cap two-cells admit the left and right terminal comparisons. The
actual associator naturality, inverse square and unitor mates are retained.
These are native partial pasting comparisons, not complete biadjoint identities.
-/

@[expose] public section

namespace CategoryTheory.TricategoryCells

open Bicategory TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x w v u

variable {T : Type u} [instT : TricategoryCells.{x, w, v, u} T]
variable {A X : T}

/-- Compare the complete native left cap/unitor terminal with its associator and
tensor path, retaining the actual left-unitor and naturality comparisons. -/
def leftCapUnitorTerminalIso (u : A ⟶ X) (v : X ⟶ A) (c : (u ≫ v) ⟶ 𝟙 A) :
    (((c ▷ₜ u) ▷ₜ v) ≫ (TricategoryData.lUnit₂ u ▷ₜ v)) ≫ c ≅
      ((TricategoryData.assoc₂ (u ≫ v) u v ≫ (c ▷ₜ (u ≫ v))) ≫
        (𝟙 A ◁ₜ c)) ≫ TricategoryData.lUnit₂ (𝟙 A) := by
  let P : A ⟶ A := u ≫ v
  let I : A ⟶ A := 𝟙 A
  let q0 : (P ≫ u) ≫ v ⟶ (I ≫ u) ≫ v := (c ▷ₜ u) ▷ₜ v
  let q1 : (I ≫ u) ≫ v ⟶ I ≫ P := TricategoryData.assoc₂ I u v
  let q2 : I ≫ P ⟶ P := TricategoryData.lUnit₂ P
  let q4 : (P ≫ u) ≫ v ⟶ P ≫ P := TricategoryData.assoc₂ P u v
  let q5 : P ≫ P ⟶ I ≫ P := c ▷ₜ P
  let q6 : I ≫ P ⟶ I ≫ I := I ◁ₜ c
  let q7 : I ≫ I ⟶ I := TricategoryData.lUnit₂ I
  let l0 : (I ≫ u) ≫ v ⟶ P := TricategoryData.lUnit₂ u ▷ₜ v
  let lambda : l0 ≅ q1 ≫ q2 := TricategoryCells.leftUnitorComp u v
  let naturality : q0 ≫ q1 ≅ q4 ≫ q5 := TricategoryData.assocNatL c u v
  let capNaturality : q2 ≫ c ≅ q6 ≫ q7 := (TricategoryData.lUnitNat c).symm
  change (q0 ≫ l0) ≫ c ≅ ((q4 ≫ q5) ≫ q6) ≫ q7
  exact
    Bicategory.whiskerRightIso
      (B := A ⟶ A)
      (Bicategory.whiskerLeftIso (B := A ⟶ A) q0 lambda) c ≪≫
    Bicategory.whiskerRightIso
      (B := A ⟶ A) (Bicategory.associator (B := A ⟶ A) q0 q1 q2).symm c ≪≫
    Bicategory.whiskerRightIso
      (B := A ⟶ A)
      (Bicategory.whiskerRightIso (B := A ⟶ A) naturality q2) c ≪≫
    Bicategory.associator (B := A ⟶ A) (q4 ≫ q5) q2 c ≪≫
    Bicategory.whiskerLeftIso (B := A ⟶ A) (q4 ≫ q5) capNaturality ≪≫
    (Bicategory.associator (B := A ⟶ A) (q4 ≫ q5) q6 q7).symm


/-- Compare the nested target-cap and right-unitor terminal with the common
tensor vertex, retaining the actual inverse-naturality and right-unitor mate. -/
noncomputable def rightCapUnitorTerminalIso
    (u : A ⟶ X) (v : X ⟶ A) (c : (v ≫ u) ⟶ 𝟙 X) :
    ((v ◁ₜ (u ◁ₜ c)) ≫ (v ◁ₜ TricategoryData.rUnit₂ u)) ≫ c ≅
      (((TricategoryData.assocEquiv v u (v ≫ u)).inv ≫
        ((v ≫ u) ◁ₜ c)) ≫ (c ▷ₜ 𝟙 X)) ≫ TricategoryData.rUnit₂ (𝟙 X) := by
  let Q : X ⟶ X := v ≫ u
  let I : X ⟶ X := 𝟙 X
  let EQ : (Q ≫ Q) ≌ (v ≫ (u ≫ Q)) := TricategoryData.assocEquiv v u Q
  let EI : (Q ≫ I) ≌ (v ≫ (u ≫ I)) := TricategoryData.assocEquiv v u I
  let q0 : v ≫ (u ≫ Q) ⟶ v ≫ (u ≫ I) := v ◁ₜ (u ◁ₜ c)
  let q1 : v ≫ (u ≫ I) ⟶ Q ≫ I := EI.inv
  let q2 : Q ≫ I ⟶ Q := TricategoryData.rUnit₂ Q
  let q4 : v ≫ (u ≫ Q) ⟶ Q ≫ Q := EQ.inv
  let q5 : Q ≫ Q ⟶ Q ≫ I := Q ◁ₜ c
  let q6 : Q ≫ I ⟶ I ≫ I := c ▷ₜ I
  let q7 : I ≫ I ⟶ I := TricategoryData.rUnit₂ I
  let r0 : v ≫ (u ≫ I) ⟶ Q := v ◁ₜ TricategoryData.rUnit₂ u
  let forward : q5 ≫ EI.hom ≅ EQ.hom ≫ q0 := TricategoryData.assocNatR v u c
  let inverseNat : q0 ≫ q1 ≅ q4 ≫ q5 :=
    Bicategory.SpecifiedEquivalence.inverseNaturalityIso
      EQ.toSpecified EI.toSpecified q5 q0 forward
  let rightMate : r0 ≅ q1 ≫ q2 := TricategoryCells.rightUnitorCompConjIso v u
  let capNat : q2 ≫ c ≅ q6 ≫ q7 :=
    ((TricategoryData.rightUnitor (B := T) (a := X) (b := X)).hom.naturality c).symm
  change (q0 ≫ r0) ≫ c ≅ ((q4 ≫ q5) ≫ q6) ≫ q7
  exact
    Bicategory.whiskerRightIso
      (B := X ⟶ X)
      (Bicategory.whiskerLeftIso (B := X ⟶ X) q0 rightMate) c ≪≫
    Bicategory.whiskerRightIso
      (B := X ⟶ X) (Bicategory.associator (B := X ⟶ X) q0 q1 q2).symm c ≪≫
    Bicategory.whiskerRightIso
      (B := X ⟶ X)
      (Bicategory.whiskerRightIso (B := X ⟶ X) inverseNat q2) c ≪≫
    Bicategory.associator (B := X ⟶ X) (q4 ≫ q5) q2 c ≪≫
    Bicategory.whiskerLeftIso (B := X ⟶ X) (q4 ≫ q5) capNat ≪≫
    (Bicategory.associator (B := X ⟶ X) (q4 ≫ q5) q6 q7).symm


end CategoryTheory.TricategoryCells
