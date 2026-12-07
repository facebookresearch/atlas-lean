/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedSelectImage
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber

/-!
The surjective selector `(0,1,0)` repeats the first label. Both copies have
scalar coordinate `2` at the stage `true`, and may have unequal epsilon
coefficients in the target fiber. Such a point is not a selection of a source.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualPrescribedSelectImageTests

open HigherTupleDualPrescribedFiberTests
attribute [local instance] PointwiseRingTest.typeCommRingObj

private def choose : Fin 3 → Fin 2 := ![0, 1, 0]
private theorem onto : Function.Surjective choose := by
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private abbrev selectedBase := base ≫ select A 1 choose
private abbrev Selected := higherInfinitesimalsTuple E 1 3
private abbrev SourceFiber := {x : Bool ⟶ LE // x ≫ map 1 2 aug = base}
private abbrev TargetFiber := {x : Bool ⟶ Selected // x ≫ map 1 3 aug = selectedBase}
private abbrev selectedEquiv := dualPrescribedFiberEquiv (R := R) 1 3 selectedBase

private def selectFiber (x : SourceFiber) : TargetFiber :=
  ⟨x.val ≫ select E 1 choose, by
    rw [Category.assoc, ← map_select 1 2 aug choose, ← Category.assoc, x.property]⟩

private def varying (j : Fin 3) : Bool := j = 2

private theorem mixed_zero (i j : Fin 3) :
    a (choose i) * b (varying j) (choose j) + b (varying i) (choose i) * a (choose j) = 0 := by
  have h : ∀ i j t, realVal t (choose i) * epsVal (varying j) t (choose j) +
      epsVal (varying i) t (choose i) * realVal t (choose j) = 0 := by decide
  exact ConcreteCategory.hom_ext _ _ (h i j)

private def targetEntry (j : Fin 3) : Bool ⟶ E := entry (varying j) (choose j)
private theorem targetWords (w : Fin 2 → Fin 3) : (∏ j, targetEntry (w j)) = 0 := by
  rw [Fin.prod_univ_two]
  simp only [targetEntry, entry, dualNumberObj.mk_mul_mk, scalarMul, mixed_zero,
    ← dualNumberObj.zero_eq_mk]

private def bad : TargetFiber := by
  refine ⟨lift E 1 3 targetEntry targetWords, hom_ext A 1 3 fun j ↦ ?_⟩
  rw [Category.assoc, map_coord, ← Category.assoc, lift_coord, Category.assoc, select_coord,
    base_coord]
  exact dualNumberObj.mk_fstHom _ _

private theorem badCoeff (j : Fin 3) : (selectedEquiv bad).val j = b (varying j) (choose j) := by
  change (lift E 1 3 targetEntry targetWords ≫ coord E 1 3 j) ≫ dualNumberObj.sndHom A = _
  rw [lift_coord, targetEntry, entry, dualNumberObj.mk_sndHom]

private theorem badScalar (j : Fin 3) :
    ((bad.val ≫ coord E 1 3 j) ≫ dualNumberObj.fstHom A) = a (choose j) := by
  change (lift E 1 3 targetEntry targetWords ≫ coord E 1 3 j) ≫ dualNumberObj.fstHom A = _
  rw [lift_coord, targetEntry, entry, dualNumberObj.mk_fstHom]

example : ((bad.val ≫ coord E 1 3 0) ≫ dualNumberObj.fstHom A) true = 2 ∧
    ((bad.val ≫ coord E 1 3 2) ≫ dualNumberObj.fstHom A) true = 2 ∧
    (selectedEquiv bad).val 0 true = 1 ∧ (selectedEquiv bad).val 2 true = 3 := by
  rw [badScalar, badScalar, badCoeff, badCoeff]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The native selector must repeat the actual coefficient, so this point is excluded. -/
example : bad ∉ Set.range selectFiber := by
  rintro ⟨x, hx⟩
  have same : (selectedEquiv (selectFiber x)).val 0 = (selectedEquiv (selectFiber x)).val 2 := by
    change (x.val ≫ select E 1 choose) ≫ coord E 1 3 0 ≫ dualNumberObj.sndHom A =
      (x.val ≫ select E 1 choose) ≫ coord E 1 3 2 ≫ dualNumberObj.sndHom A
    simp only [Category.assoc, select_coord_assoc]
    rfl
  rw [hx, badCoeff, badCoeff] at same
  exact (by decide : (1 : A) ≠ 3) (ConcreteCategory.congr_hom same true)

private theorem selectedEntry (j : Fin 3) :
    (selectFiber (supplied true)).val ≫ coord E 1 3 j = entry true (choose j) := by
  change (point true ≫ select E 1 choose) ≫ coord E 1 3 j = _
  rw [Category.assoc, select_coord, point_coord]

/-- A genuine source survives, including both copies and the other source label. -/
example : ((selectFiber (supplied true)).val ≫ coord E 1 3 0) true = ((2, 3) : A × A) ∧
    ((selectFiber (supplied true)).val ≫ coord E 1 3 1) true = ((0, 2) : A × A) ∧
    ((selectFiber (supplied true)).val ≫ coord E 1 3 2) true = ((2, 3) : A × A) := by
  rw [selectedEntry, selectedEntry, selectedEntry]
  exact ⟨rfl, rfl, rfl⟩

example (x : TargetFiber) : x ∈ Set.range selectFiber ↔
    ∀ i j, choose i = choose j → (selectedEquiv x).val i = (selectedEquiv x).val j :=
  mem_range_dualPrescribedFiber_select_iff (R := R) 1 2 3 base choose onto x

end HigherTupleDualPrescribedSelectImageTests
