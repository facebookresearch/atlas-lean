/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerFunctor
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleBinaryProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
Two noncommuting shears of the rank-two integer module act on both coordinates of its
chosen square. The zeroth power retains a specified singleton subtype of `Bool`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj

namespace ModuleFinitePowerFunctorTest

open ModuleObjCat.FinitePower

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := ModuleObjCat.regular (C := Type) ℤ
private abbrev V := ModuleObjCat.binaryProduct A A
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

private def firstShear : V ⟶ V :=
  ModuleObjCat.Hom.ofPointLaws (↾fun p : ℤ × ℤ ↦ (p.1 + p.2, p.2))
    (by
      intro T x y
      apply ConcreteCategory.hom_ext
      intro t
      let u : ℤ × ℤ := x t
      let v : ℤ × ℤ := y t
      change (u.1 + v.1 + (u.2 + v.2), u.2 + v.2) =
        (u.1 + u.2 + (v.1 + v.2), u.2 + v.2)
      exact Prod.ext (add_add_add_comm _ _ _ _) rfl)
    (by
      intro T r x
      apply ConcreteCategory.hom_ext
      intro t
      let a : ℤ := r t
      let u : ℤ × ℤ := x t
      change (a * u.1 + a * u.2, a * u.2) = (a * (u.1 + u.2), a * u.2)
      exact Prod.ext (mul_add _ _ _).symm rfl)

private def secondShear : V ⟶ V :=
  ModuleObjCat.Hom.ofPointLaws (↾fun p : ℤ × ℤ ↦ (p.1, p.1 + p.2))
    (by
      intro T x y
      apply ConcreteCategory.hom_ext
      intro t
      let u : ℤ × ℤ := x t
      let v : ℤ × ℤ := y t
      change (u.1 + v.1, u.1 + v.1 + (u.2 + v.2)) =
        (u.1 + v.1, u.1 + u.2 + (v.1 + v.2))
      exact Prod.ext rfl (add_add_add_comm _ _ _ _))
    (by
      intro T r x
      apply ConcreteCategory.hom_ext
      intro t
      let a : ℤ := r t
      let u : ℤ × ℤ := x t
      change (a * u.1, a * u.1 + a * u.2) = (a * u.1, a * (u.1 + u.2))
      exact Prod.ext rfl (mul_add _ _ _).symm)

private noncomputable abbrev F := powerFunctor Z terminalZ 2
private def input : (power V Z 2).X := (((2 : ℤ), (5 : ℤ)), (((3 : ℤ), (-4 : ℤ)), token))

private noncomputable def readAt (f : F.obj V ⟶ F.obj V) (i : Fin 2) : ℤ × ℤ :=
  (projection V Z 2 i).hom (f.hom input)

example : readAt (F.map (firstShear ≫ secondShear)) 0 = ((7, 12) : ℤ × ℤ) ∧
    readAt (F.map (firstShear ≫ secondShear)) 1 = ((-1, -5) : ℤ × ℤ) := by
  exact ⟨rfl, rfl⟩

example : readAt (F.map firstShear ≫ F.map secondShear) 0 = ((7, 12) : ℤ × ℤ) ∧
    readAt (F.map firstShear ≫ F.map secondShear) 1 = ((-1, -5) : ℤ × ℤ) := by
  exact ⟨rfl, rfl⟩

example : readAt (F.map (secondShear ≫ firstShear)) 0 = ((9, 7) : ℤ × ℤ) ∧
    readAt (F.map (secondShear ≫ firstShear)) 1 = ((2, -1) : ℤ × ℤ) := by
  exact ⟨rfl, rfl⟩

example (i : Fin 2) :
    F.map firstShear ≫ (powerProjection Z terminalZ 2 i).app V =
      (powerProjection Z terminalZ 2 i).app V ≫ firstShear :=
  (powerProjection Z terminalZ 2 i).naturality firstShear

private noncomputable abbrev F₀ := powerFunctor Z terminalZ 0

example : F₀.obj V = Z := rfl
example : F₀.obj A = Z := rfl

private noncomputable def emptyMap : Token ⟶ Token :=
  (F₀.map (ModuleObjCat.binaryProductFst A A)).hom

example : (emptyMap token).val = true := rfl

end ModuleFinitePowerFunctorTest
