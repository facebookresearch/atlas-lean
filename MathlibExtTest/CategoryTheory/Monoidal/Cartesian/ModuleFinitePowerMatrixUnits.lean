/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrixUnits
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrix
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrix
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import Mathlib.Tactic.FinCases

/-!
A scalar shear in `M₂(ℤ)` is invertible. On `E₀₀` the inverse must act by right
multiplication: it yields `E₀₀ - E₀₁`, not `E₀₀`. The singular scalar `E₀₁`
sends both `E₁₁` and zero to zero on the native rank-one carrier.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj ModuleObj

namespace ModuleFinitePowerMatrixUnitsTest

open ModuleObjCat.FinitePower
open ModuleFinitePowerMatrixTest
  (S token terminalS terminalS_carrier rankOne globalS entry coefficient scalarMap)
attribute [local instance] PointwiseRingTest.typeRingObj

private def shear (off : ℤ) : S :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then off else 0
private def row (off : ℤ) : Matrix (Fin 1) (Fin 1) globalS :=
  Matrix.of fun _ _ ↦ ↾fun _ ↦ shear off

private theorem rightInverse : row 1 * row (-1) = 1 := by
  apply Matrix.ext
  intro i j
  apply ConcreteCategory.ext_apply
  rintro ⟨⟩
  apply Matrix.ext
  intro a b
  fin_cases i
  fin_cases j
  fin_cases a <;> fin_cases b <;> rfl

private theorem leftInverse : row (-1) * row 1 = 1 := by
  apply Matrix.ext
  intro i j
  apply ConcreteCategory.ext_apply
  rintro ⟨⟩
  apply Matrix.ext
  intro a b
  fin_cases i
  fin_cases j
  fin_cases a <;> fin_cases b <;> rfl

private abbrev unitRow : (Matrix (Fin 1) (Fin 1) globalS)ˣ :=
  ⟨row 1, row (-1), rightInverse, leftInverse⟩
private abbrev readMatrix := matrixEquiv terminalS terminalS_carrier 1 1

private theorem identity_read : toMatrix terminalS terminalS_carrier (𝟙 rankOne) = 1 := by
  apply Matrix.ext
  intro i j
  apply ConcreteCategory.ext_apply
  rintro ⟨⟩
  apply Matrix.ext
  intro a b
  fin_cases i
  fin_cases j
  fin_cases a <;> fin_cases b <;> rfl

private theorem comp_read (a b : Matrix (Fin 1) (Fin 1) globalS) (h : a * b = 1) :
    scalarMap a ≫ scalarMap b = 𝟙 rankOne := by
  apply readMatrix.injective
  change toMatrix terminalS terminalS_carrier (scalarMap a ≫ scalarMap b) =
    toMatrix terminalS terminalS_carrier (𝟙 rankOne)
  rw [toMatrix_comp, identity_read]
  exact (congrArg₂ (· * ·) (readMatrix.apply_symm_apply a)
    (readMatrix.apply_symm_apply b)).trans h

private def nativeIso : rankOne ≅ rankOne where
  hom := scalarMap (row 1)
  inv := scalarMap (row (-1))
  hom_inv_id := comp_read _ _ rightInverse
  inv_hom_id := comp_read _ _ leftInverse

private theorem inverse_arrow : inv nativeIso.hom = scalarMap (row (-1)) :=
  IsIso.inv_eq_of_hom_inv_id nativeIso.hom_inv_id

private def e00 : 𝟙_ Type ⟶ rankOne.X := ↾fun _ ↦ (entry 0 0, token)

example : (e00 ≫ (inv nativeIso.hom).hom ≫ regularCoordinate terminalS 1 0) PUnit.unit 0 1 = -1 ∧
    (shear (-1) * entry 0 0) 0 1 = 0 := by
  rw [inverse_arrow]
  exact ⟨rfl, rfl⟩

example : toMatrix terminalS terminalS_carrier (inv nativeIso.hom) 0 0 PUnit.unit 0 1 = -1 := by
  rw [inverse_arrow]
  rfl

private abbrev singular := scalarMap (coefficient 0 1)
private def e11 : 𝟙_ Type ⟶ rankOne.X := ↾fun _ ↦ (entry 1 1, token)
private def zeroInput : 𝟙_ Type ⟶ rankOne.X := ↾fun _ ↦ ((0 : S), token)

private theorem singular_reads : e11 ≫ singular.hom = zeroInput ≫ singular.hom := by
  apply ConcreteCategory.ext_apply
  rintro ⟨⟩
  apply Prod.ext
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · rfl

example : ¬ ∃ g : rankOne ⟶ rankOne, singular ≫ g = 𝟙 rankOne := by
  rintro ⟨g, hg⟩
  have h := congrArg (fun f : 𝟙_ Type ⟶ rankOne.X ↦ f ≫ g.hom) singular_reads
  have hg' : singular.hom ≫ g.hom = 𝟙 rankOne.X := congrArg ModuleObjCat.Hom.hom hg
  simp only [Category.assoc, hg', Category.comp_id] at h
  have bad := congrArg (fun f : 𝟙_ Type ⟶ rankOne.X ↦
    (f ≫ regularCoordinate terminalS 1 0) PUnit.unit 1 1) h
  exact (by decide : (1 : ℤ) ≠ 0) bad

example : IsIso (scalarMap (row 1)) :=
  (isIso_iff_isUnit_toMatrix terminalS terminalS_carrier _).2
    ⟨unitRow, (readMatrix.apply_symm_apply (row 1)).symm⟩

example : toMatrix terminalS terminalS_carrier (inv nativeIso.hom) = row (-1) :=
  toMatrix_inv_eq_unit_inv terminalS terminalS_carrier nativeIso.hom unitRow
    (readMatrix.apply_symm_apply (row 1)).symm

end ModuleFinitePowerMatrixUnitsTest
