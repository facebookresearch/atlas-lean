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

/-! For rank one over the matrix ring, the scalar factors themselves need not commute. -/

private abbrev S := Matrix (Fin 2) (Fin 2) ℤ
private abbrev regularS := ModuleObjCat.regular (C := Type) S

private def terminalS : ModuleObjCat (C := Type) S where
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

private def terminalS_carrier : IsTerminal terminalS.X :=
  IsTerminal.ofUniqueHom (fun _ ↦ uniqueMap) (fun _ _ ↦ maps_equal _ _)

private abbrev rankOne := power regularS terminalS 1
private abbrev globalS := (𝟙_ (Type) ⟶ S)

private def entry (i j : Fin 2) : S := Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0

private def coefficient (i j : Fin 2) : Matrix (Fin 1) (Fin 1) globalS :=
  Matrix.of fun _ _ ↦ ↾fun _ ↦ entry i j

private noncomputable def scalarMap (a : Matrix (Fin 1) (Fin 1) globalS) : rankOne ⟶ rankOne :=
  ofMatrix terminalS terminalS_carrier a

private def unitInput : 𝟙_ (Type) ⟶ rankOne.X := ↾fun _ ↦ ((1 : S), token)

private def readUnit (f : rankOne ⟶ rankOne) : S :=
  (unitInput ≫ f.hom ≫ regularCoordinate terminalS 1 0) PUnit.unit

example : readUnit (scalarMap (coefficient 0 1) ≫ scalarMap (coefficient 1 0)) = entry 0 0 := by
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

example : readUnit (scalarMap (coefficient 0 1 * coefficient 1 0)) = entry 0 0 := by
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

example : readUnit (scalarMap (coefficient 1 0) ≫ scalarMap (coefficient 0 1)) = entry 1 1 := by
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

example : readUnit (scalarMap (coefficient 1 0 * coefficient 0 1)) = entry 1 1 := by
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end ModuleFinitePowerMatrixTest
