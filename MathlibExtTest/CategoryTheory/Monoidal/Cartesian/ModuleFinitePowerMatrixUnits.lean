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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.Defs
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

namespace OneSidedInverse

open ModuleFinitePowerMatrixTest (Token uniqueMap maps_equal)

private abbrev V := ℕ →₀ ℤ
private abbrev E := Module.End ℤ V

private def upShift : E := Finsupp.lmapDomain ℤ ℤ Nat.succ
private def downShift : E := Finsupp.lcomapDomain Nat.succ Nat.succ_injective
private def e₀ : V := Finsupp.single 0 1

private theorem down_up : downShift * upShift = 1 := by
  apply LinearMap.ext
  intro v
  exact Finsupp.leftInverse_lcomapDomain_mapDomain (R := ℤ) (M := ℤ)
    Nat.succ Nat.succ_injective v

private theorem down_e₀ : downShift e₀ = 0 := by
  ext i
  simp [downShift, e₀]

private theorem up_down_e₀ : (upShift * downShift) e₀ = 0 := by
  rw [mul_apply_eq_comp, down_e₀, map_zero]

private def tailModule : ModuleObjCat (C := Type) E where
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

private def tailTerminal : IsTerminal tailModule.X :=
  IsTerminal.ofUniqueHom (fun _ ↦ uniqueMap) (fun _ _ ↦ maps_equal _ _)

private abbrev regularPower := power (ModuleObjCat.regular (C := Type) E) tailModule 1
private abbrev Rows := Matrix (Fin 1) (Fin 1) (𝟙_ Type ⟶ E)
private def entryRow (a : E) : Rows := Matrix.of fun _ _ ↦ ↾fun _ ↦ a
private abbrev rightMultiply (a : E) : regularPower ⟶ regularPower :=
  ofMatrix tailModule tailTerminal (entryRow a)

private theorem entry_mul (a b : E) : entryRow a * entryRow b = entryRow (a * b) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_one, entryRow, Matrix.of_apply]
  rfl

private theorem entry_one : entryRow (1 : E) = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i
  fin_cases j
  rfl

private def matrixAtZero (m : Rows) : ℤ := (m 0 0 PUnit.unit e₀) 0

/-- One product of the original rank-one matrices is the identity. In the reverse order,
its scalar kills the zeroth basis vector, instead of fixing it. -/
example : entryRow downShift * entryRow upShift = 1 ∧
    matrixAtZero (entryRow upShift * entryRow downShift) = 0 ∧ matrixAtZero 1 = 1 := by
  constructor
  · rw [entry_mul, down_up, entry_one]
  · constructor
    · rw [entry_mul]
      change ((upShift * downShift) e₀) 0 = 0
      rw [up_down_e₀]
      rfl
    · rw [← entry_one]
      change e₀ 0 = 1
      simp [e₀]

private theorem arrow_apply (a : E) (x : E × Token) :
    (rightMultiply a).hom x = (x.1 * a, token) := by
  let y : E × Token := (rightMultiply a).hom x
  change y = (x.1 * a, token)
  refine Prod.ext ?_ (Subtype.ext (y.2.property.trans token.property.symm))
  let probe : 𝟙_ Type ⟶ regularPower.X := ↾fun _ ↦ x
  have h := ofMatrix_value tailModule tailTerminal (entryRow a) probe (0 : Fin 1)
  rw [Fin.sum_univ_one] at h
  exact congrArg (fun f : 𝟙_ Type ⟶ E ↦ f PUnit.unit) h

private theorem composite_apply (a b : E) (x : E × Token) :
    (rightMultiply a ≫ rightMultiply b).hom x = (x.1 * (a * b), token) := by
  change (rightMultiply b).hom ((rightMultiply a).hom x) = _
  rw [arrow_apply, arrow_apply, mul_assoc]

private def point (a : E) : 𝟙_ Type ⟶ regularPower.X := ↾fun _ ↦ (a, token)

private def readAtZero (f : regularPower ⟶ regularPower) : ℤ :=
  (((point 1 ≫ f.hom ≫ regularCoordinate tailModule 1 0) PUnit.unit) e₀) 0

/-- The actual rank-one arrows compose to the identity only in the displayed order.
The unit input reads `0` in the opposite order and `1` under the identity. -/
example : rightMultiply downShift ≫ rightMultiply upShift = 𝟙 regularPower ∧
    readAtZero (rightMultiply upShift ≫ rightMultiply downShift) = 0 ∧
    readAtZero (𝟙 regularPower) = 1 := by
  constructor
  · apply ModuleObjCat.hom_ext
    apply ConcreteCategory.ext_apply
    rintro ⟨a, t⟩
    have h := composite_apply downShift upShift ((a : E), (t : Token))
    rw [down_up, mul_one] at h
    exact h.trans (Prod.ext rfl (Subtype.ext (token.property.trans t.property.symm)))
  · constructor
    · have h := congrArg (fun x : E × Token ↦ (x.1 e₀) 0)
        (composite_apply upShift downShift (1, token))
      change readAtZero (rightMultiply upShift ≫ rightMultiply downShift) =
        (((1 : E) * (upShift * downShift)) e₀) 0 at h
      rw [one_mul, up_down_e₀] at h
      exact h
    · change e₀ 0 = 1
      simp [e₀]

private abbrev missingCoordinate : E := 1 - upShift * downShift

private theorem missing_up : missingCoordinate * upShift = 0 := by
  change (1 - upShift * downShift) * upShift = 0
  rw [sub_mul, one_mul, mul_assoc, down_up, mul_one, sub_self]

private theorem missing_at_zero : (missingCoordinate e₀) 0 = 1 := by
  change (e₀ - (upShift * downShift) e₀) 0 = 1
  rw [up_down_e₀, sub_zero]
  simp [e₀]

/-- The shift arrow has no inverse in the other order, not just a failed candidate.
The original points with scalar `1 - upShift * downShift` and zero collide under it. -/
example : ¬ ∃ g : regularPower ⟶ regularPower,
    rightMultiply upShift ≫ g = 𝟙 regularPower := by
  rintro ⟨g, hg⟩
  have collision : point missingCoordinate ≫ (rightMultiply upShift).hom =
      point 0 ≫ (rightMultiply upShift).hom := by
    apply ConcreteCategory.ext_apply
    rintro ⟨⟩
    change (rightMultiply upShift).hom (missingCoordinate, token) =
      (rightMultiply upShift).hom ((0 : E), token)
    have h : missingCoordinate * upShift = (0 : E) * upShift :=
      missing_up.trans (zero_mul upShift).symm
    exact (arrow_apply upShift (missingCoordinate, token)).trans
      ((congrArg (fun v : E ↦ (v, token)) h).trans
        (arrow_apply upShift ((0 : E), token)).symm)
  have h := congrArg (fun f : 𝟙_ Type ⟶ regularPower.X ↦ f ≫ g.hom) collision
  have hg' : (rightMultiply upShift).hom ≫ g.hom = 𝟙 regularPower.X :=
    congrArg ModuleObjCat.Hom.hom hg
  simp only [Category.assoc, hg', Category.comp_id] at h
  have bad := congrArg (fun f : 𝟙_ Type ⟶ regularPower.X ↦
    (((f ≫ regularCoordinate tailModule 1 0) PUnit.unit) e₀) 0) h
  change (missingCoordinate e₀) 0 = 0 at bad
  exact (by decide : (1 : ℤ) ≠ 0) (missing_at_zero.symm.trans bad)

end OneSidedInverse

end ModuleFinitePowerMatrixUnitsTest
