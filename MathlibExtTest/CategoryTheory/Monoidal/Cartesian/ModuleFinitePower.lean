/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleBinaryProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
The empty power retains a singleton subtype of `Bool`. The module lift of two different
linear maps and the carrier lift of a separate family use the same nested Cartesian carrier.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj

namespace ModuleFinitePowerTest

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

private def times (k : ℤ) : A ⟶ A :=
  ModuleObjCat.Hom.ofPointLaws (↾fun x : ℤ ↦ k * x)
    (fun x y ↦ ConcreteCategory.hom_ext _ _ fun t ↦ mul_add k (x t) (y t))
    (fun a x ↦ ConcreteCategory.hom_ext _ _ fun t ↦ mul_left_comm k (a t) (x t))

private def moduleLegs (i : Fin 2) : A ⟶ A := if i = 0 then times 2 else times (-3)
private def moduleTuple : A ⟶ power A Z 2 :=
  Fan.IsLimit.lift (moduleIsLimit A Z terminalZ 2) moduleLegs

private def carrierLegs (i : Fin 2) : Bool ⟶ A.X :=
  ↾fun b ↦ (if i = 0 then (if b then 11 else 5) else (if b then -7 else 3) : ℤ)
private def carrierTuple : Bool ⟶ (power A Z 2).X :=
  Fan.IsLimit.lift (carrierIsLimit A Z terminalZ 2) carrierLegs
private def reindex : Unit ⟶ Bool := ↾fun _ ↦ true

example : power A Z 0 = Z := rfl

private def emptyModuleTuple : A ⟶ power A Z 0 :=
  Fan.IsLimit.lift (moduleIsLimit A Z terminalZ 0) Fin.elim0

private def emptyCarrierTuple : Bool ⟶ (power A Z 0).X :=
  Fan.IsLimit.lift (carrierIsLimit A Z terminalZ 0) Fin.elim0

example : (emptyModuleTuple.hom (4 : ℤ)).val = true := rfl
example : (emptyCarrierTuple false).val = true := rfl

example : (projection A Z 2 0).hom (moduleTuple.hom (4 : ℤ)) = (8 : ℤ) ∧
    (projection A Z 2 1).hom (moduleTuple.hom (4 : ℤ)) = (-12 : ℤ) := by
  change (2 : ℤ) * 4 = 8 ∧ (-3 : ℤ) * 4 = -12
  decide

example : ((reindex ≫ carrierTuple) ≫ (projection A Z 2 0).hom) () = (11 : ℤ) ∧
    ((reindex ≫ carrierTuple) ≫ (projection A Z 2 1).hom) () = (-7 : ℤ) ∧
    (projection A Z 2 0).hom (carrierTuple false) = (5 : ℤ) := by
  change (11 : ℤ) = 11 ∧ (-7 : ℤ) = -7 ∧ (5 : ℤ) = 5
  decide

example (i : Fin 2) : moduleTuple ≫ projection A Z 2 i = moduleLegs i :=
  Fan.IsLimit.fac (moduleIsLimit A Z terminalZ 2) moduleLegs i

example (i : Fin 2) : carrierTuple ≫ (projection A Z 2 i).hom = carrierLegs i :=
  Fan.IsLimit.fac (carrierIsLimit A Z terminalZ 2) carrierLegs i

end ModuleFinitePowerTest
