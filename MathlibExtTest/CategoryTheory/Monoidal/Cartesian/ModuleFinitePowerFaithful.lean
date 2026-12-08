/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerFaithful
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerFunctor
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleBinaryProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! The two projections of a chosen square distinguish scalar maps on non-diagonal
inputs. The second projection of each powered diagonal separately reads the original map. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj ModuleObj

namespace ModuleFinitePowerFaithfulTest

open ModuleObjCat.FinitePower

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := ModuleObjCat.regular (C := Type) ℤ
private abbrev Token := {b : Bool // b = true}
private def token : Token := ⟨true, rfl⟩

private instance : Subsingleton Token :=
  ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩

private def discard {T : Type} : T ⟶ Token := ↾fun _ ↦ token

private theorem sameToToken {T : Type} (f g : T ⟶ Token) : f = g :=
  ConcreteCategory.ext_apply fun _ ↦ Subsingleton.elim _ _

private def Z : ModuleObjCat (C := Type) ℤ where
  X := Token
  moduleObj := {
    zero := discard
    add := discard
    neg := discard
    smul := discard
    zero_add := sameToToken _ _
    add_zero := sameToToken _ _
    add_assoc := sameToToken _ _
    left_neg := sameToToken _ _
    right_neg := sameToToken _ _
    add_comm := sameToToken _ _
    one_smul := sameToToken _ _
    mul_smul := sameToToken _ _
    smul_add := sameToToken _ _
    add_smul := sameToToken _ _ }

private def terminalZ : IsTerminal Z.X :=
  IsTerminal.ofUniqueHom (fun _ ↦ discard) (fun _ _ ↦ sameToToken _ _)

private def scale (k : ℤ) : A ⟶ A :=
  ModuleObjCat.Hom.ofPointLaws (↾fun x : ℤ ↦ x * k)
    (by
      intro T x y
      apply ConcreteCategory.ext_apply
      intro t
      let a : ℤ := x t
      let b : ℤ := y t
      change (a + b) * k = a * k + b * k
      exact add_mul a b k)
    (by
      intro T r x
      apply ConcreteCategory.ext_apply
      intro t
      let a : ℤ := r t
      let b : ℤ := x t
      change (a * b) * k = a * (b * k)
      exact mul_assoc a b k)

private abbrev F := powerFunctor Z terminalZ 2
private abbrev square := power A Z 2

private def readPair (f : square ⟶ square) (x : square.X) : ℤ × ℤ × Bool :=
  let y : ℤ × (ℤ × Token) := f.hom x
  ((projection A Z 2 0).hom (f.hom x), (projection A Z 2 1).hom (f.hom x), y.2.2.val)

private def firstInput : square.X := ((3 : ℤ), ((-5 : ℤ), token))
private def secondInput : square.X := ((-2 : ℤ), ((7 : ℤ), token))

example : readPair (F.map (scale 2)) firstInput = (6, -10, true) ∧
    readPair (F.map (scale 3)) firstInput = (9, -15, true) := ⟨rfl, rfl⟩

example : readPair (F.map (scale 2)) secondInput = (-4, 14, true) ∧
    readPair (F.map (scale 3)) secondInput = (-6, 21, true) := ⟨rfl, rfl⟩

private def diagonal : A ⟶ square := moduleLift A Z terminalZ 2 (fun _ ↦ 𝟙 A)

private def recover (f : square ⟶ square) : A ⟶ A :=
  diagonal ≫ f ≫ projection A Z 2 1

example : (recover (F.map (scale 2))).hom (4 : ℤ) = (8 : ℤ) ∧
    (recover (F.map (scale 3))).hom (4 : ℤ) = (12 : ℤ) ∧
    (recover (F.map (scale 2))).hom (-3 : ℤ) = (-6 : ℤ) ∧
    (recover (F.map (scale 3))).hom (-3 : ℤ) = (-9 : ℤ) := ⟨rfl, rfl, rfl, rfl⟩

example : F.Faithful := powerFunctor_faithful Z terminalZ (by decide : 0 < 2)

end ModuleFinitePowerFaithfulTest
