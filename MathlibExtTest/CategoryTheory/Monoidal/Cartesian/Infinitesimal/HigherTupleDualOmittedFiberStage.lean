/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualOmittedFiber
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-!
Swapping the Boolean stage exchanges two different scalar-plus-epsilon tuples. The
selector retains labels zero and two, and label one has zero scalar but may carry a
nonzero epsilon annihilating the quadratic products of retained scalars.
-/

noncomputable section

open CategoryTheory Limits higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualOmittedFiberStageTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 8
private abbrev R := CommRingObjCat.mk A
private abbrev D := dualNumberObj A
private abbrev L (n : ℕ) := higherInfinitesimalsTuple A 2 n
private abbrev LD (n : ℕ) := higherInfinitesimalsTuple D 2 n
private abbrev aug : CommRingObjCat.mk D ⟶ R := ⟨dualNumberObj.fstHom A⟩
private def swap : Bool ⟶ Bool := ↾Bool.not
private def labels : Fin 2 ↪ Fin 3 :=
  ⟨![0, 2], by decide⟩
private theorem hole : (1 : Fin 3) ∉ Set.range labels := by
  rintro ⟨j, hj⟩
  exact (by decide : ∀ j : Fin 2, (![0, 2] : Fin 2 → Fin 3) j ≠ 1) j hj

private def realVal (t : Bool) : Fin 3 → A := if t then ![6, 0, 2] else ![2, 0, 6]
private def epsVal (other spare t : Bool) (i : Fin 3) : A :=
  if i = 1 then (if spare then 6 else 2)
  else (if t then (![4, 0, 2] : Fin 3 → A) i else (![2, 0, 6] : Fin 3 → A) i) +
    (if other then 2 else 0)
private def scalar (i : Fin 3) : Bool ⟶ A := ↾fun t ↦ realVal t i
private def epsilon (other spare : Bool) (i : Fin 3) : Bool ⟶ A :=
  ↾fun t ↦ epsVal other spare t i
private def entry (other spare : Bool) (i : Fin 3) : Bool ⟶ D :=
  dualNumberObj.mk (scalar i) (epsilon other spare i)

private theorem scalarWords (w : Fin 3 → Fin 3) : (∏ j, scalar (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.ext_apply fun t ↦
    (by decide : ∀ t i j l, realVal t i * realVal t j * realVal t l = 0) t (w 0) (w 1) (w 2)

private theorem entryWords (other spare : Bool) (w : Fin 3 → Fin 3) :
    (∏ j, entry other spare (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  simp only [entry, dualNumberObj.mk_mul_mk, dualNumberObj.zero_eq_mk]
  apply dualNumberObj.hom_ext
  · simp only [dualNumberObj.mk_fstHom]
    exact (Fin.prod_univ_three (fun j ↦ scalar (w j))).symm.trans (scalarWords w)
  · simp only [dualNumberObj.mk_sndHom]
    apply ConcreteCategory.ext_apply
    intro t
    exact (by decide : ∀ o b t i j l,
      realVal t i * realVal t j * epsVal o b t l +
        (realVal t i * epsVal o b t j + epsVal o b t i * realVal t j) * realVal t l = 0)
      other spare t (w 0) (w 1) (w 2)

private def base : Bool ⟶ L 3 := lift A 2 3 scalar scalarWords
private theorem baseCoord (i : Fin 3) : base ≫ coord A 2 3 i = scalar i := lift_coord _ _ _ _ _ _
private def point (other spare : Bool) : Bool ⟶ LD 3 :=
  lift D 2 3 (entry other spare) (entryWords other spare)
private theorem pointCoord (other spare : Bool) (i : Fin 3) :
    point other spare ≫ coord D 2 3 i = entry other spare i := lift_coord _ _ _ _ _ _
private theorem aboveBase (other spare : Bool) : point other spare ≫ map 2 3 aug = base := by
  apply hom_ext A 2 3
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc, pointCoord, entry,
    dualNumberObj.mk_fstHom, baseCoord]

private abbrev movedBase := swap ≫ base
private theorem movedCoord (i : Fin 3) : movedBase ≫ coord A 2 3 i = swap ≫ scalar i := by
  rw [Category.assoc, baseCoord]
private theorem omittedZero (i : Fin 3) (hi : i ∉ Set.range labels) :
    movedBase ≫ coord A 2 3 i = 0 := by
  rw [movedCoord]
  fin_cases i
  · exact (hi ⟨0, rfl⟩).elim
  · exact ConcreteCategory.ext_apply fun t ↦ by cases t <;> rfl
  · exact (hi ⟨1, rfl⟩).elim

private def moved (other spare : Bool) : {x : Bool ⟶ LD 3 // x ≫ map 2 3 aug = movedBase} :=
  ⟨swap ≫ point other spare, (Category.assoc _ _ _).trans
    (congrArg (fun q ↦ swap ≫ q) (aboveBase other spare))⟩
private abbrev comparison :=
  dualPrescribedFiberZeroOmittedEquiv (R := R) 2 3 2 movedBase labels omittedZero
private abbrev restrictThenSelect (other spare : Bool) : Bool ⟶ LD 2 :=
  (comparison (moved other spare)).1.val
private def selectThenRestrict (other spare : Bool) : Bool ⟶ LD 2 :=
  swap ≫ (point other spare ≫ select D 2 labels)

private theorem selectRead (other spare : Bool) (j : Fin 2) :
    restrictThenSelect other spare ≫ coord D 2 2 j = swap ≫ entry other spare (labels j) := by
  change ((swap ≫ point other spare) ≫ select D 2 labels) ≫ coord D 2 2 j = _
  rw [Category.assoc, select_coord, Category.assoc, pointCoord]

private theorem restrictRead (other spare : Bool) (j : Fin 2) :
    selectThenRestrict other spare ≫ coord D 2 2 j = swap ≫ entry other spare (labels j) := by
  rw [selectThenRestrict, Category.assoc, Category.assoc, select_coord, pointCoord]

example (other spare : Bool) :
    restrictThenSelect other spare = selectThenRestrict other spare := by
  apply hom_ext D 2 2
  intro j
  exact (selectRead other spare j).trans (restrictRead other spare j).symm

example : (restrictThenSelect false false ≫ coord D 2 2 0) false = ((6, 4) : A × A) ∧
    (selectThenRestrict false false ≫ coord D 2 2 0) false = ((6, 4) : A × A) ∧
    (restrictThenSelect false true ≫ coord D 2 2 1) false = ((2, 2) : A × A) ∧
    (selectThenRestrict true false ≫ coord D 2 2 1) false = ((2, 4) : A × A) ∧
    (point false false ≫ coord D 2 3 0) false = ((2, 2) : A × A) := by
  rw [selectRead, restrictRead, selectRead, restrictRead, pointCoord]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private abbrev Omitted := {i : Fin 3 // i ∉ Set.range labels}

private theorem omittedRead (other spare : Bool) :
    ((comparison (moved other spare)).2 (⟨1, hole⟩ : Omitted)).val false =
      epsVal other spare true 1 := by
  change (swap ≫ point other spare ≫ coord D 2 3 1 ≫ dualNumberObj.sndHom A) false = _
  rw [← Category.assoc (point other spare), pointCoord, entry, dualNumberObj.mk_sndHom]
  rfl

example : ((comparison (moved false false)).2 (⟨1, hole⟩ : Omitted)).val false = 2 ∧
    ((comparison (moved false true)).2 (⟨1, hole⟩ : Omitted)).val false = 6 ∧
    (swap ≫ point false true ≫ coord D 2 3 1) false = ((0, 6) : A × A) := by
  rw [omittedRead, omittedRead, pointCoord]
  exact ⟨rfl, rfl, rfl⟩
private def choice (spare : Bool) (_ : Omitted) :
    {b : Bool ⟶ A // ∀ v : Fin 2 → Fin 2,
      b * (∏ j, movedBase ≫ coord A 2 3 (labels (v j))) = 0} :=
  ⟨↾fun _ ↦ if spare then 6 else 0, fun v ↦ by
    rw [Fin.prod_univ_two, movedCoord, movedCoord]
    exact ConcreteCategory.ext_apply fun t ↦
      (by decide : ∀ b t i j, (if b then (6 : A) else 0) *
        (realVal (!t) (labels i) * realVal (!t) (labels j)) = 0) spare t (v 0) (v 1)⟩

example : ((∏ j : Fin 2, movedBase ≫ coord A 2 3 (labels j)) false) = (4 : A) := by
  rw [Fin.prod_univ_two, movedCoord, movedCoord]
  rfl

private abbrev selected (other : Bool) := (comparison (moved other false)).1
private abbrev assembled (other spare : Bool) :=
  (comparison.symm (selected other, choice spare)).val

private theorem assembled_hole (other spare : Bool) :
    assembled other spare ≫ coord D 2 3 1 =
      dualNumberObj.mk (swap ≫ scalar 1) (choice spare ⟨1, hole⟩).val := by
  unfold assembled comparison dualPrescribedFiberZeroOmittedEquiv dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord, movedCoord]
  rw [Function.extend_apply' _ _ _ hole, dite_eq_left hole]

private theorem assembled_selected (other spare : Bool) (j : Fin 2) :
    assembled other spare ≫ coord D 2 3 (labels j) = swap ≫ entry other false (labels j) := by
  unfold assembled comparison dualPrescribedFiberZeroOmittedEquiv dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord, movedCoord, labels.injective.extend_apply,
    Equiv.coe_fn_mk]
  change dualNumberObj.mk (swap ≫ scalar (labels j))
    (restrictThenSelect other false ≫ coord D 2 2 j ≫ dualNumberObj.sndHom A) = _
  rw [← Category.assoc, selectRead, entry, Category.assoc, dualNumberObj.mk_sndHom]
  apply dualNumberObj.hom_ext
  · rw [dualNumberObj.mk_fstHom, Category.assoc, dualNumberObj.mk_fstHom]
  · rw [dualNumberObj.mk_sndHom, Category.assoc, dualNumberObj.mk_sndHom]

example : (assembled false false ≫ coord D 2 3 1) false = ((0, 0) : A × A) ∧
    (assembled false true ≫ coord D 2 3 1) false = ((0, 6) : A × A) ∧
    (assembled false true ≫ coord D 2 3 (labels 1)) false = ((2, 2) : A × A) ∧
    (assembled true false ≫ coord D 2 3 (labels 1)) false = ((2, 4) : A × A) := by
  rw [assembled_hole, assembled_hole, assembled_selected, assembled_selected]
  exact ⟨rfl, rfl, rfl, rfl⟩

end HigherTupleDualOmittedFiberStageTests
