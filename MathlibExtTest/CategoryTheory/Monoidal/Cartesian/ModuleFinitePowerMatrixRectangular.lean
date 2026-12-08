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
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Fin

/-!
For matrix scalars, the graph of right multiplication by `a` has the retraction
`(x,y) ↦ x * (1 - a * b) + y * b`. The rectangular matrices detect the order of the coefficients.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped RingObj

namespace ModuleFinitePowerMatrixRectangularTest

open ModuleObjCat.FinitePower

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev S := Matrix (Fin 2) (Fin 2) ℤ
private abbrev A := ModuleObjCat.regular (C := Type) S
private abbrev Scalar := 𝟙_ Type ⟶ S

private def emptyArrow {T : Type} : T ⟶ PUnit := ↾fun _ ↦ PUnit.unit

private theorem emptyExt {T : Type} (f g : T ⟶ PUnit) : f = g :=
  ConcreteCategory.ext_apply fun _ ↦ Subsingleton.elim _ _

private def Z : ModuleObjCat (C := Type) S where
  X := PUnit
  moduleObj := {
    zero := emptyArrow
    add := emptyArrow
    neg := emptyArrow
    smul := emptyArrow
    zero_add := emptyExt _ _
    add_zero := emptyExt _ _
    add_assoc := emptyExt _ _
    left_neg := emptyExt _ _
    right_neg := emptyExt _ _
    add_comm := emptyExt _ _
    one_smul := emptyExt _ _
    mul_smul := emptyExt _ _
    smul_add := emptyExt _ _
    add_smul := emptyExt _ _ }

private def terminalZ : IsTerminal Z.X := IsTerminal.ofUniqueHom (fun _ ↦ emptyArrow)
  (fun _ _ ↦ emptyExt _ _)

private abbrev short := power A Z 1
private abbrev wide := power A Z 2
private abbrev a : S := Matrix.single 0 1 1
private abbrev b : S := Matrix.single 1 0 1
private abbrev c : S := 1 - a * b
private abbrev e00 : S := Matrix.single 0 0 1
private abbrev e11 : S := Matrix.single 1 1 1

private def graphRow : Matrix (Fin 1) (Fin 2) Scalar :=
  Matrix.of fun _ j ↦ ↾fun _ ↦ if j = 0 then (1 : S) else a

private def retractionColumn : Matrix (Fin 2) (Fin 1) Scalar :=
  Matrix.of fun i _ ↦ ↾fun _ ↦ if i = 0 then c else b

private def graph : short ⟶ wide := ofMatrix Z terminalZ graphRow
private def retract : wide ⟶ short := ofMatrix Z terminalZ retractionColumn

private def shortPoint (x : S) : 𝟙_ Type ⟶ short.X := ↾fun _ ↦ (x, PUnit.unit)
private def widePoint (x y : S) : 𝟙_ Type ⟶ wide.X := ↾fun _ ↦ (x, (y, PUnit.unit))

private abbrev readCoordinate {n : ℕ} (x : 𝟙_ Type ⟶ (power A Z n).X) (j : Fin n) : S :=
  (x ≫ regularCoordinate Z n j) PUnit.unit

-- Reading the rectangular matrices uses their actual global unit-vector probes.
example : toMatrix Z terminalZ graph 0 1 PUnit.unit 0 1 = 1 ∧
    toMatrix Z terminalZ graph 0 1 PUnit.unit 1 0 = 0 := ⟨rfl, rfl⟩

example : toMatrix Z terminalZ retract 0 0 PUnit.unit 0 0 = 0 ∧
    toMatrix Z terminalZ retract 0 0 PUnit.unit 1 1 = 1 ∧
    toMatrix Z terminalZ retract 1 0 PUnit.unit 1 0 = 1 := ⟨rfl, rfl, rfl⟩

-- The upper coordinate is `b * a = E₁₁`, not `a * b = E₀₀`.
example : readCoordinate (shortPoint b ≫ graph.hom) 0 1 0 = 1 ∧
    readCoordinate (shortPoint b ≫ graph.hom) 1 0 0 = 0 ∧
    readCoordinate (shortPoint b ≫ graph.hom) 1 1 1 = 1 := ⟨rfl, rfl, rfl⟩

example : readCoordinate (shortPoint b ≫ (graph ≫ retract).hom) 0 1 0 = 1 := rfl

example : readCoordinate (widePoint 1 e00 ≫ (retract ≫ graph).hom) 0 0 0 = 0 ∧
    readCoordinate (widePoint 1 e00 ≫ (retract ≫ graph).hom) 0 1 1 = 1 ∧
    readCoordinate (widePoint 1 e00 ≫ (retract ≫ graph).hom) 1 = 0 := by
  refine ⟨rfl, rfl, ?_⟩
  apply Matrix.ext
  intro i j
  revert i j
  simp only [Fin.forall_fin_two]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

-- The rank-one composite is the identity on arbitrary carrier inputs.
example : graph ≫ retract = 𝟙 short := by
  apply ModuleObjCat.hom_ext
  apply ConcreteCategory.ext_apply
  intro p
  let x : S := p.1
  refine Prod.ext ?_ ?_
  · change ∑ i : Fin 2, (if i = 0 then (∑ _ : Fin 1, x * 1) else ∑ _ : Fin 1, x * a) *
      (if i = 0 then c else b) = x
    rw [Fin.sum_univ_two]
    change (∑ _ : Fin 1, x * 1) * c + (∑ _ : Fin 1, x * a) * b = x
    simp only [Fin.sum_univ_one, mul_one]
    change x * (1 - a * b) + (x * a) * b = x
    rw [mul_sub, mul_one, mul_assoc, sub_add_cancel]
  · change (_ : PUnit) = _
    exact Subsingleton.elim _ _

-- The dropped kernel coordinate witnesses a collision for the actual retraction.
private theorem collision : widePoint 0 e00 ≫ retract.hom = widePoint 0 0 ≫ retract.hom := by
  apply ConcreteCategory.ext_apply
  intro t
  refine Prod.ext ?_ ?_
  · change (_ : S) = _
    apply Matrix.ext
    intro i j
    revert i j
    simp only [Fin.forall_fin_two]
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · change (_ : PUnit) = _
    exact Subsingleton.elim _ _

example : ¬ ∃ g : short ⟶ wide, retract ≫ g = 𝟙 wide := by
  rintro ⟨g, h⟩
  have hh := congrArg (fun f : wide ⟶ wide ↦ f.hom) h
  have hp := congrArg (fun f : 𝟙_ Type ⟶ short.X ↦ f ≫ g.hom) collision
  change (widePoint 0 e00 ≫ retract.hom) ≫ g.hom =
    (widePoint 0 0 ≫ retract.hom) ≫ g.hom at hp
  rw [Category.assoc, Category.assoc] at hp
  change retract.hom ≫ g.hom = 𝟙 wide.X at hh
  rw [hh, Category.comp_id, Category.comp_id] at hp
  have cross := congrArg (fun p : 𝟙_ Type ⟶ wide.X ↦ readCoordinate p 1 0 0) hp
  have impossible : (1 : ℤ) = 0 := cross
  exact one_ne_zero impossible

end ModuleFinitePowerMatrixRectangularTest
