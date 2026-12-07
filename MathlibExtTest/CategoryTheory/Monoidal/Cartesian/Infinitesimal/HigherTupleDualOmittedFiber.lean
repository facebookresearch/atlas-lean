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
The prescribed pair `(2,0)` modulo `4` is restricted to the first label. The retained
pair `(2,3)` extends with omitted epsilon `0` or `2`, but not with omitted epsilon `1`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualOmittedFiberTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 4
private abbrev E := dualNumberObj A
private abbrev P := 𝟙_ Type
private abbrev R := CommRingObjCat.mk A
private abbrev aug : CommRingObjCat.mk E ⟶ R := ⟨dualNumberObj.fstHom A⟩
private abbrev DL (n : ℕ) := higherInfinitesimalsTuple E 1 n
private def c (a : A) : P ⟶ A := ↾fun _ ↦ a
private def labels : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun {_ _} _ ↦ Subsingleton.elim _ _⟩
private def scalars : Fin 2 → A := ![2, 0]
private abbrev scalar (i : Fin 2) := c (scalars i)
private theorem scalarWords (w : Fin 2 → Fin 2) : (∏ j, scalar (w j)) = 0 := by
  rw [Fin.prod_univ_two]
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  exact (by decide : ∀ i j, scalars i * scalars j = 0) (w 0) (w 1)
private def base : P ⟶ higherInfinitesimalsTuple A 1 2 := lift A 1 2 scalar scalarWords
private abbrev smallBase := base ≫ select A 1 labels

private theorem baseCoord (i : Fin 2) : base ≫ coord A 1 2 i = scalar i := lift_coord _ _ _ _ _ _
private theorem baseZero (i : Fin 2) (hi : i ∉ Set.range labels) : base ≫ coord A 1 2 i = 0 := by
  rw [baseCoord]
  fin_cases i
  · exact (hi ⟨0, rfl⟩).elim
  · rfl
private theorem smallBaseCoord (j : Fin 1) : smallBase ≫ coord A 1 1 j = c 2 := by
  change (base ≫ select A 1 labels) ≫ coord A 1 1 j = _
  rw [Category.assoc, select_coord, baseCoord]
  rfl

private def retained (_ : Fin 1) : P ⟶ E := dualNumberObj.mk (c 2) (c 3)
private theorem retainedWords (w : Fin 2 → Fin 1) : (∏ j, retained (w j)) = 0 := by
  rw [Fin.prod_univ_two]
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  change (((2 : A) * 2, (2 : A) * 3 + 3 * 2) : A × A) = (0, 0)
  decide
private def small : {x : P ⟶ DL 1 // x ≫ map 1 1 aug = smallBase} :=
  ⟨lift E 1 1 retained retainedWords, by
    apply hom_ext A 1 1
    intro j
    rw [Category.assoc, map_coord, ← Category.assoc, lift_coord, retained,
      dualNumberObj.mk_fstHom, smallBaseCoord]⟩

private abbrev unused := {i : Fin 2 // i ∉ Set.range labels}
private theorem unusedOne : (1 : Fin 2) ∉ Set.range labels := by
  rintro ⟨j, hj⟩
  exact (by decide : (0 : Fin 2) ≠ 1) hj
private abbrev spare : unused := ⟨1, unusedOne⟩
private def omitValue (alt : Bool) : A := if alt then 2 else 0
private def choices (alt : Bool) (_ : unused) :
    {z : P ⟶ A // ∀ w : Fin 1 → Fin 1, z * (∏ l, base ≫ coord A 1 2 (labels (w l))) = 0} :=
  ⟨c (omitValue alt), fun w ↦ by
    rw [Fin.prod_univ_one, baseCoord]
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    change omitValue alt * 2 = 0
    cases alt <;> decide⟩

private abbrev equiv := dualPrescribedFiberZeroOmittedEquiv (R := R) 1 2 1 base labels baseZero
private abbrev assembled (alt : Bool) := (equiv.symm (small, choices alt)).val

private theorem assembled_zero (alt : Bool) :
    assembled alt ≫ coord E 1 2 0 = dualNumberObj.mk (c 2) (c 3) := by
  unfold assembled equiv dualPrescribedFiberZeroOmittedEquiv dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord, baseCoord]
  rw [show (0 : Fin 2) = labels 0 from rfl, labels.injective.extend_apply]
  simp only [Equiv.coe_fn_mk, small]
  change dualNumberObj.mk (c 2)
    (lift E 1 1 retained retainedWords ≫ coord E 1 1 0 ≫ dualNumberObj.sndHom A) = _
  rw [← Category.assoc, lift_coord, retained, dualNumberObj.mk_sndHom]

private theorem assembled_one (alt : Bool) :
    assembled alt ≫ coord E 1 2 1 = dualNumberObj.mk (c 0) (c (omitValue alt)) := by
  unfold assembled equiv dualPrescribedFiberZeroOmittedEquiv dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord, baseCoord]
  rw [Function.extend_apply' _ _ _ unusedOne, dite_eq_left unusedOne]
  rfl

example : (assembled false ≫ coord E 1 2 1) PUnit.unit = ((0, 0) : A × A) ∧
    (assembled true ≫ coord E 1 2 1) PUnit.unit = ((0, 2) : A × A) := by
  rw [assembled_one, assembled_one]
  exact ⟨rfl, rfl⟩

example (alt : Bool) :
    (assembled alt ≫ select E 1 labels ≫ coord E 1 1 0) PUnit.unit = ((2, 3) : A × A) := by
  rw [select_coord, show labels 0 = 0 from rfl, assembled_zero]
  rfl

private def fullEps (i : Fin 2) : P ⟶ A := c (![3, 2] i)
private def entry (i : Fin 2) : P ⟶ E := dualNumberObj.mk (scalar i) (fullEps i)
private theorem entryWords (w : Fin 2 → Fin 2) : (∏ j, entry (w j)) = 0 := by
  rw [Fin.prod_univ_two]
  simp only [entry, dualNumberObj.mk_mul_mk, dualNumberObj.zero_eq_mk]
  apply dualNumberObj.hom_ext
  · simp only [dualNumberObj.mk_fstHom]
    exact (Fin.prod_univ_two (fun j ↦ scalar (w j))).symm.trans (scalarWords w)
  · simp only [dualNumberObj.mk_sndHom]
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    exact (by decide : ∀ i j, scalars i * (![3, 2] : Fin 2 → A) j +
      (![3, 2] : Fin 2 → A) i * scalars j = 0) (w 0) (w 1)
private def supplied : {x : P ⟶ DL 2 // x ≫ map 1 2 aug = base} :=
  ⟨lift E 1 2 entry entryWords, by
    apply hom_ext A 1 2
    intro i
    rw [Category.assoc, map_coord, ← Category.assoc, lift_coord, entry,
      dualNumberObj.mk_fstHom, baseCoord]⟩

example : ((equiv supplied).1.val ≫ coord E 1 1 0) PUnit.unit = ((2, 3) : A × A) := by
  change ((lift E 1 2 entry entryWords ≫ select E 1 labels) ≫ coord E 1 1 0) PUnit.unit = _
  rw [Category.assoc, select_coord, lift_coord]
  rfl

example : ((equiv supplied).2 spare).val PUnit.unit = 2 := by
  change (lift E 1 2 entry entryWords ≫ coord E 1 2 1 ≫ dualNumberObj.sndHom A) PUnit.unit = _
  rw [← Category.assoc, lift_coord, entry, dualNumberObj.mk_sndHom]
  rfl

example : (equiv (equiv.symm (small, choices false))).1 = small := by
  rw [Equiv.apply_symm_apply]

private def nonzeroScalars (_ : Fin 2) : P ⟶ A := c 2
private def nonzeroBase : P ⟶ higherInfinitesimalsTuple A 1 2 :=
  lift A 1 2 nonzeroScalars fun w ↦ by
    rw [Fin.prod_univ_two]
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    change (2 : A) * 2 = 0
    decide
private def padded (i : Fin 2) : P ⟶ E :=
  dualNumberObj.mk (nonzeroScalars i) (c (if i = 0 then 3 else 0))

private theorem badMixed : ((padded 0 * padded 1) ≫ dualNumberObj.sndHom A) PUnit.unit = 2 := by
  rw [padded, padded, dualNumberObj.mk_mul_mk, dualNumberObj.mk_sndHom]
  rfl

example : ¬ ∃ x : P ⟶ DL 2, ∀ i, x ≫ coord E 1 2 i = padded i := by
  rintro ⟨x, hx⟩
  have he := prod_coord E 1 2 x (id : Fin 2 → Fin 2)
  rw [Fin.prod_univ_two, id_eq, id_eq, hx, hx] at he
  have h := congrArg (fun f : P ⟶ E ↦ (f ≫ dualNumberObj.sndHom A) PUnit.unit) he
  exact (by decide : (2 : A) ≠ 0) (badMixed.symm.trans h)

private def alternative (_ : Fin 2) : P ⟶ E := dualNumberObj.mk (c 2) (c 3)
private def alternativeLift : P ⟶ DL 2 :=
  lift E 1 2 alternative fun w ↦ by
    rw [Fin.prod_univ_two]
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    change (((2 : A) * 2, (2 : A) * 3 + 3 * 2) : A × A) = (0, 0)
    decide

example : alternativeLift ≫ map 1 2 aug = nonzeroBase := by
  apply hom_ext A 1 2
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc, alternativeLift, lift_coord,
    alternative, dualNumberObj.mk_fstHom, nonzeroBase, lift_coord]
  rfl

example : (alternativeLift ≫ select E 1 labels ≫ coord E 1 1 0) PUnit.unit = ((2, 3) : A × A) := by
  rw [select_coord, alternativeLift, lift_coord]
  rfl

end HigherTupleDualOmittedFiberTests
