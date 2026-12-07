/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerYoneda
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleBinaryProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
The rank-two test classifies a literal nested pair and reconstructs an independently supplied
coordinate family. Restriction from the Boolean stage to the unit stage selects `true` for both
vectors and scalars. The rank-zero inverse retains the specified singleton subtype.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj

namespace ModuleFinitePowerYonedaTest

open ModuleObjCat.FinitePower

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := ModuleObjCat.regular (C := Type) ℤ
private abbrev Token := {b : Bool // b = true}
private def token : Token := ⟨true, rfl⟩
private local instance : Subsingleton Token :=
  ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩

private def uniqueMap {T : Type} : T ⟶ Token := ↾fun _ ↦ token

private theorem maps_equal {T : Type} (f g : T ⟶ Token) : f = g :=
  ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _

private def Z : ModuleObjCat (C := Type) ℤ where
  X := Token
  moduleObj := {
    zero := uniqueMap
    add := uniqueMap
    neg := uniqueMap
    smul := uniqueMap
    zero_add := maps_equal _ _
    add_zero := maps_equal _ _
    add_assoc := maps_equal _ _
    left_neg := maps_equal _ _
    right_neg := maps_equal _ _
    add_comm := maps_equal _ _
    one_smul := maps_equal _ _
    mul_smul := maps_equal _ _
    smul_add := maps_equal _ _
    add_smul := maps_equal _ _ }

private def terminalZ : IsTerminal Z.X := IsTerminal.ofUniqueHom (fun _ ↦ uniqueMap)
  (fun _ _ ↦ maps_equal _ _)

private def selectTrue : Unit ⟶ Bool := ↾fun _ ↦ true
private def scalars : Bool ⟶ ℤ := ↾fun b ↦ if b then 2 else 9

private def whole : Bool ⟶ (power A Z 2).X :=
  ↾fun b ↦ if b then ((7 : ℤ), ((-11 : ℤ), token)) else ((5 : ℤ), ((13 : ℤ), token))

private def coordinates (i : Fin 2) : Bool ⟶ A.X :=
  ↾fun b ↦ (if i = 0 then (if b then 17 else 5) else (if b then -19 else 13) : ℤ)

private noncomputable def compared (n : ℕ) := yonedaCoordinateIso A Z terminalZ n

example : ((compared 2).hom.app (op Bool) whole 0) true = (7 : ℤ) ∧
    ((compared 2).hom.app (op Bool) whole 1) true = (-11 : ℤ) ∧
    ((compared 2).hom.app (op Bool) whole 0) false = (5 : ℤ) := by
  exact ⟨rfl, rfl, rfl⟩

private noncomputable def reconstructed : Bool ⟶ (power A Z 2).X :=
  (compared 2).inv.app (op Bool) coordinates

private noncomputable def restrictThenReconstruct : Unit ⟶ (power A Z 2).X :=
  (compared 2).inv.app (op Unit) ((coordinatePresheaf A 2).map selectTrue.op coordinates)

private noncomputable def reconstructThenRestrict : Unit ⟶ (power A Z 2).X :=
  (ModuleObj.yonedaModule ℤ (power A Z 2)).map selectTrue.op reconstructed

private noncomputable def reconstructEmpty : Unit ⟶ Token :=
  (compared 0).inv.app (op Unit) Fin.elim0

example : reconstructed true = ((17 : ℤ), ((-19 : ℤ), token)) := rfl

example : restrictThenReconstruct () = ((17 : ℤ), ((-19 : ℤ), token)) := rfl

example : reconstructThenRestrict () = ((17 : ℤ), ((-19 : ℤ), token)) := rfl

example : (reconstructEmpty ()).val = true := rfl

private noncomputable def restrictedWhole : Unit ⟶ (power A Z 2).X :=
  (ModuleObj.yonedaModule ℤ (power A Z 2)).map selectTrue.op whole

example : ((compared 2).hom.app (op Unit) restrictedWhole 0) () = (7 : ℤ) ∧
    ((compared 2).hom.app (op Unit) restrictedWhole 1) () = (-11 : ℤ) := ⟨rfl, rfl⟩

example : ((coordinatePresheaf A 2).map selectTrue.op
    ((compared 2).hom.app (op Bool) whole) 0) () = (7 : ℤ) ∧
    ((coordinatePresheaf A 2).map selectTrue.op
      ((compared 2).hom.app (op Bool) whole) 1) () = (-11 : ℤ) := ⟨rfl, rfl⟩

private def chosenScalar : Unit ⟶ ℤ := (yonedaRingObj ℤ).map selectTrue.op scalars

example : chosenScalar () = (2 : ℤ) := rfl

example : ((coordinatePresheaf A 2).map selectTrue.op (scalars • coordinates) 0) () =
    (34 : ℤ) ∧ ((coordinatePresheaf A 2).map selectTrue.op (scalars • coordinates) 1) () =
    (-38 : ℤ) := by
  change (2 : ℤ) * 17 = 34 ∧ (2 : ℤ) * (-19) = -38
  decide

private noncomputable def restrictedCoordinates : Fin 2 → (Unit ⟶ A.X) :=
  (coordinatePresheaf A 2).map selectTrue.op coordinates

example : (chosenScalar • restrictedCoordinates 0) () = (34 : ℤ) ∧
    (chosenScalar • restrictedCoordinates 1) () = (-38 : ℤ) := by
  change (2 : ℤ) * 17 = 34 ∧ (2 : ℤ) * (-19) = -38
  decide

private def times (k : ℤ) : A ⟶ A :=
  ModuleObjCat.Hom.ofPointLaws (↾fun x : ℤ ↦ k * x)
    (fun x y ↦ ConcreteCategory.hom_ext _ _ fun t ↦ mul_add k (x t) (y t))
    (fun a x ↦ ConcreteCategory.hom_ext _ _ fun t ↦ mul_left_comm k (a t) (x t))

private def linearCoordinates (i : Fin 2) : A ⟶ A := if i = 0 then times 3 else times (-4)

private noncomputable def comparisonLift : ℤ ⟶ (power A Z 2).X :=
  (compared 2).inv.app (op ℤ) (fun i ↦ (linearCoordinates i).hom)

example : comparisonLift 2 = ((6 : ℤ), ((-8 : ℤ), token)) := by
  change ((3 : ℤ) * 2, (((-4 : ℤ) * 2), token)) = (6, (-8, token))
  rfl

example : (moduleLift A Z terminalZ 2 linearCoordinates).hom (2 : ℤ) =
    ((6 : ℤ), ((-8 : ℤ), token)) := by
  change ((3 : ℤ) * 2, (((-4 : ℤ) * 2), token)) = (6, (-8, token))
  rfl

example (x : (ModuleObj.yonedaModule ℤ (power A Z 2)).obj (op Bool)) :
    (compared 2).hom.app (op Unit) ((ModuleObj.yonedaModule ℤ (power A Z 2)).map selectTrue.op x) =
      (coordinatePresheaf A 2).map selectTrue.op ((compared 2).hom.app (op Bool) x) :=
  PresheafOfModules.naturality_apply (compared 2).hom selectTrue.op x

end ModuleFinitePowerYonedaTest
