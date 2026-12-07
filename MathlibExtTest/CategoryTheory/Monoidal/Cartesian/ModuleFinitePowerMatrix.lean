/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrix
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleBinaryProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
The two integral shears act in different orders on a Boolean family of input vectors.
Both the internal composite and the arrow assembled from the matrix product are evaluated
on the original nested Cartesian carrier. The rank-zero carrier is a singleton subtype.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj

namespace ModuleFinitePowerMatrixTest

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

private abbrev G := (𝟙_ (Type) ⟶ ℤ)
private abbrev P := power A Z 2

private def first : Matrix (Fin 2) (Fin 2) G :=
  Matrix.of fun i j ↦ ↾fun _ ↦ (if i = j then 1 else if i = 0 then 2 else 0 : ℤ)

private def second : Matrix (Fin 2) (Fin 2) G :=
  Matrix.of fun i j ↦ ↾fun _ ↦ (if i = j then 1 else if i = 1 then 3 else 0 : ℤ)

private def vectors : Bool ⟶ P.X :=
  ↾fun b ↦ if b then ((2 : ℤ), ((5 : ℤ), token)) else ((-1 : ℤ), ((4 : ℤ), token))

private noncomputable def sequential : Bool ⟶ P.X :=
  vectors ≫ (ofMatrix Z terminalZ first ≫ ofMatrix Z terminalZ second).hom

private noncomputable def multiplied : Bool ⟶ P.X :=
  vectors ≫ (ofMatrix Z terminalZ (first * second)).hom

private noncomputable def reversed : Bool ⟶ P.X :=
  vectors ≫ (ofMatrix Z terminalZ second ≫ ofMatrix Z terminalZ first).hom

example : sequential true = ((29 : ℤ), ((9 : ℤ), token)) := by rfl
example : sequential false = ((5 : ℤ), ((2 : ℤ), token)) := by rfl
example : multiplied true = ((29 : ℤ), ((9 : ℤ), token)) := by rfl
example : multiplied false = ((5 : ℤ), ((2 : ℤ), token)) := by rfl
example : reversed true = ((17 : ℤ), ((39 : ℤ), token)) := by rfl
example : reversed false = ((11 : ℤ), ((26 : ℤ), token)) := by rfl

private noncomputable def forwardMatrix : Matrix (Fin 2) (Fin 2) G :=
  toMatrix Z terminalZ (ofMatrix Z terminalZ first ≫ ofMatrix Z terminalZ second)

private noncomputable def backwardMatrix : Matrix (Fin 2) (Fin 2) G :=
  toMatrix Z terminalZ (ofMatrix Z terminalZ second ≫ ofMatrix Z terminalZ first)

example : forwardMatrix 0 0 PUnit.unit = (7 : ℤ) ∧
    forwardMatrix 1 1 PUnit.unit = (1 : ℤ) := ⟨rfl, rfl⟩

example : backwardMatrix 0 0 PUnit.unit = (1 : ℤ) ∧
    backwardMatrix 1 1 PUnit.unit = (7 : ℤ) := ⟨rfl, rfl⟩

example : toMatrix Z terminalZ (ofMatrix Z terminalZ first ≫ ofMatrix Z terminalZ second) =
    first * second := by
  rw [toMatrix_comp]
  exact congrArg₂ (· * ·) ((matrixEquiv Z terminalZ 2 2).apply_symm_apply first)
    ((matrixEquiv Z terminalZ 2 2).apply_symm_apply second)

end ModuleFinitePowerMatrixTest
