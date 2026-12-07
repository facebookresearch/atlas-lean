/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedSelect
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber

/-!
The selector `(0,0,0)` repeats the first label and omits the second. At the stage
`true` the prescribed tuple `(2,0)` modulo `4` is sent to `(2,2,2)`. The original
admissible directions `(1,0)` and `(3,2)` restrict to distinct constant directions.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualPrescribedSelectTests

open HigherTupleDualPrescribedFiberTests
attribute [local instance] PointwiseRingTest.typeCommRingObj

private def labels (_ : Fin 3) : Fin 2 := 0
private abbrev selectedBase := base ≫ select A 1 labels
private abbrev selectedLocus := higherInfinitesimalsTuple E 1 3
private abbrev selectedEquiv := dualPrescribedFiberEquiv (R := R) 1 3 selectedBase

private theorem selectedBaseCoord (j : Fin 3) :
    selectedBase ≫ coord A 1 3 j = a (labels j) := by
  change (base ≫ select A 1 labels) ≫ coord A 1 3 j = _
  rw [Category.assoc, select_coord, base_coord]

private def selectedPoint (alt : Bool) :
    {x : Bool ⟶ selectedLocus // x ≫ map 1 3 aug = selectedBase} :=
  ⟨(supplied alt).val ≫ select E 1 labels, by
    rw [Category.assoc, ← map_select 1 2 aug labels, ← Category.assoc, (supplied alt).property]⟩

private def selectedDirection (alt : Bool) :
    {v : Fin 3 → (Bool ⟶ A) // ∀ w : Fin 2 → Fin 3,
      (∑ j, v (w j) * ∏ l ∈ Finset.univ.erase j, selectedBase ≫ coord A 1 3 (w l)) = 0} :=
  ⟨b alt ∘ labels, fun w ↦ by
    simpa only [Function.comp_apply, selectedBaseCoord, base_coord, independent] using
      (independent alt).property (labels ∘ w)⟩

private abbrev readThenSelect (alt : Bool) := (e (supplied alt)).val ∘ labels
private abbrev selectThenRead (alt : Bool) := (selectedEquiv (selectedPoint alt)).val
private abbrev liftThenSelect (alt : Bool) := (e.symm (independent alt)).val ≫ select E 1 labels
private abbrev selectThenLift (alt : Bool) := (selectedEquiv.symm (selectedDirection alt)).val

private theorem readThenSelect_eq (alt t : Bool) (j : Fin 3) :
    readThenSelect alt j t = epsVal alt t (labels j) := nativeForward alt t (labels j)

private theorem selectThenRead_eq (alt t : Bool) (j : Fin 3) :
    selectThenRead alt j t = epsVal alt t (labels j) := by
  change ((point alt ≫ select E 1 labels) ≫ coord E 1 3 j ≫ dualNumberObj.sndHom A) t = _
  rw [Category.assoc, select_coord_assoc, ← Category.assoc, point_coord, entry,
    dualNumberObj.mk_sndHom]
  rfl

private theorem liftThenSelect_entry (alt : Bool) (j : Fin 3) :
    liftThenSelect alt ≫ coord E 1 3 j = entry alt (labels j) := by
  unfold liftThenSelect
  rw [Category.assoc, select_coord, inverseEntry]

private theorem selectThenLift_entry (alt : Bool) (j : Fin 3) :
    selectThenLift alt ≫ coord E 1 3 j = entry alt (labels j) := by
  unfold selectThenLift selectedEquiv dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord, selectedBaseCoord, selectedDirection,
    Function.comp_apply, entry]

example (j : Fin 3) : (selectedBase ≫ coord A 1 3 j) true = 2 := by
  rw [selectedBaseCoord]
  rfl

example : (e (supplied false)).val 1 true = 0 ∧ (e (supplied true)).val 1 true = 2 := by
  rw [nativeForward, nativeForward]
  decide

example (j : Fin 3) : readThenSelect false j true = 1 ∧ readThenSelect true j true = 3 := by
  rw [readThenSelect_eq, readThenSelect_eq]
  change epsVal false true 0 = 1 ∧ epsVal true true 0 = 3
  decide

example (j : Fin 3) : selectThenRead false j true = 1 ∧ selectThenRead true j true = 3 := by
  rw [selectThenRead_eq, selectThenRead_eq]
  change epsVal false true 0 = 1 ∧ epsVal true true 0 = 3
  decide

example (j : Fin 3) :
    (liftThenSelect false ≫ coord E 1 3 j) true = ((2, 1) : A × A) ∧
    (liftThenSelect true ≫ coord E 1 3 j) true = ((2, 3) : A × A) := by
  rw [liftThenSelect_entry, liftThenSelect_entry]
  exact ⟨rfl, rfl⟩

example (j : Fin 3) :
    (selectThenLift false ≫ coord E 1 3 j) true = ((2, 1) : A × A) ∧
    (selectThenLift true ≫ coord E 1 3 j) true = ((2, 3) : A × A) := by
  rw [selectThenLift_entry, selectThenLift_entry]
  exact ⟨rfl, rfl⟩

private abbrev comparison := dualPrescribedFiberEquiv_select (R := R) 1 2 3 base labels

example (alt : Bool) : selectThenRead alt = readThenSelect alt :=
  congrArg Subtype.val (comparison.1 (supplied alt))

example (alt : Bool) : selectThenLift alt = liftThenSelect alt :=
  congrArg Subtype.val (comparison.2 (independent alt))

end HigherTupleDualPrescribedSelectTests
