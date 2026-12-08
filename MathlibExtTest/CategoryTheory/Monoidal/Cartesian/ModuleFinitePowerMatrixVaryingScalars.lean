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
import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingPointwise
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Data.ZMod.Basic

/-!
A residue restriction ties together the two components of every global matrix entry.
The rank-one matrix maps are evaluated on the original coordinates at both stages.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj

namespace ModuleFinitePowerMatrixVaryingScalarsTest

open ModuleObjCat.FinitePower
open WalkingParallelPair WalkingParallelPairHom

private abbrev C := WalkingParallelPair ⥤ Type

private def reduction : RingCat.of (ZMod 8) ⟶ RingCat.of (ZMod 4) :=
  RingCat.ofHom (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4))

private abbrev residueDiagram := parallelPair reduction reduction
private def R : RingObjCat C := RingObjCat.ofFunctor residueDiagram
private abbrev A := ModuleObjCat.regular R.X
private abbrev Global := (𝟙_ C ⟶ R.X)

private def global (a : ZMod 8) : Global where
  app := fun j ↦ match j with
    | zero => ↾fun _ ↦ a
    | one => ↾fun _ ↦ reduction.hom a
  naturality := by
    intro i j f
    cases f with
    | id => cases i <;> rfl
    | left => rfl
    | right => rfl

private def Z : ModuleObjCat R.X where
  X := 𝟙_ C
  moduleObj := {
    zero := toUnit _
    add := toUnit _
    neg := toUnit _
    smul := toUnit _
    zero_add := isTerminalTensorUnit.hom_ext _ _
    add_zero := isTerminalTensorUnit.hom_ext _ _
    add_assoc := isTerminalTensorUnit.hom_ext _ _
    left_neg := isTerminalTensorUnit.hom_ext _ _
    right_neg := isTerminalTensorUnit.hom_ext _ _
    add_comm := isTerminalTensorUnit.hom_ext _ _
    one_smul := isTerminalTensorUnit.hom_ext _ _
    mul_smul := isTerminalTensorUnit.hom_ext _ _
    smul_add := isTerminalTensorUnit.hom_ext _ _
    add_smul := isTerminalTensorUnit.hom_ext _ _ }

private abbrev terminalZ : IsTerminal Z.X := isTerminalTensorUnit (C := C)
private abbrev P := power A Z 1

private def input : R.X ⟶ P.X := carrierLift A Z terminalZ 1 (fun _ ↦ 𝟙 R.X)

-- An independent rank-one arrow, using right multiplication and the original first projection.
private def timesScalar (a : Global) : A ⟶ A :=
  let h : R.X ⟶ R.X := lift (𝟙 R.X) (toUnit R.X ≫ a) ≫ μ[R.X]
  have read {T : C} (x : T ⟶ R.X) : x ≫ h = x * (toUnit T ≫ a) := by
    change x ≫ lift (𝟙 R.X) (toUnit R.X ≫ a) ≫ μ[R.X] = _
    rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit]
    rfl
  ModuleObjCat.Hom.ofPointLaws h
    (by
      intro T x y
      let x' : T ⟶ R.X := x
      let y' : T ⟶ R.X := y
      change (x' + y') ≫ h = (x' ≫ h) + (y' ≫ h)
      rw [read, read, read, add_mul])
    (by
      intro T r x
      let x' : T ⟶ R.X := x
      change (r * x') ≫ h = r * (x' ≫ h)
      rw [read, read, mul_assoc])

private def independent : P ⟶ P :=
  moduleLift A Z terminalZ 1 (fun i ↦ projection A Z 1 i ≫ timesScalar (global 5))

private def fromMatrix : P ⟶ P :=
  ofMatrix Z terminalZ (Matrix.of fun (_ _ : Fin 1) ↦ global 7)

example : (toMatrix Z terminalZ independent 0 0).app zero PUnit.unit = (5 : ZMod 8) ∧
    (toMatrix Z terminalZ independent 0 0).app one PUnit.unit = (1 : ZMod 4) := by
  exact ⟨rfl, rfl⟩

-- Read the actual input and output projections at independent points of the two stages.
example : (input ≫ regularCoordinate Z 1 0).app zero (3 : ZMod 8) = (3 : ZMod 8) ∧
    (input ≫ regularCoordinate Z 1 0).app one (1 : ZMod 4) = (1 : ZMod 4) := by
  exact ⟨rfl, rfl⟩

example : (input ≫ fromMatrix.hom ≫ regularCoordinate Z 1 0).app zero
      (3 : ZMod 8) = (5 : ZMod 8) ∧
    (input ≫ fromMatrix.hom ≫ regularCoordinate Z 1 0).app one
      (1 : ZMod 4) = (3 : ZMod 4) := by
  exact ⟨rfl, rfl⟩

example : (input ≫ independent.hom ≫ regularCoordinate Z 1 0).app zero
      (3 : ZMod 8) = (7 : ZMod 8) ∧
    (input ≫ independent.hom ≫ regularCoordinate Z 1 0).app one
      (1 : ZMod 4) = (1 : ZMod 4) := by
  exact ⟨rfl, rfl⟩

-- The stage entries 7 and 1 exist independently but cannot form a global entry.
example : ¬ ∃ a : Global, a.app zero PUnit.unit = (7 : ZMod 8) ∧
    a.app one PUnit.unit = (1 : ZMod 4) := by
  rintro ⟨a, high, low⟩
  have square := ConcreteCategory.congr_hom (a.naturality left) PUnit.unit
  change (a.app one PUnit.unit : ZMod 4) = reduction.hom (a.app zero PUnit.unit) at square
  rw [high, low] at square
  exact (by decide : (1 : ZMod 4) ≠ reduction.hom 7) square

end ModuleFinitePowerMatrixVaryingScalarsTest
