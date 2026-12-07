/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualRescale
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-!
Over `ZMod 64` the units `3` and `5` act on the two labels of an order-two tuple.
The independently supplied source and target lifts satisfy the cubic word conditions;
the scalar and epsilon coordinates both move.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleDualRescaleTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 64
private abbrev R := CommRingObjCat.mk A
private abbrev E := dualNumberObj A
private abbrev L := higherInfinitesimalsTuple A 2 2
private abbrev LE := higherInfinitesimalsTuple E 2 2
private abbrev aug : CommRingObjCat.mk E ⟶ R := CommRingObjCat.Hom.mk (dualNumberObj.fstHom A)

private def scalar : Bool → Fin 2 → A := fun moved ↦ if moved then ![12, 60] else ![4, 12]
private def eps : Bool → Fin 2 → A := fun moved ↦ if moved then ![12, 36] else ![4, 20]
private def unitValue : Fin 2 → A := ![3, 5]
private def invValue : Fin 2 → A := ![43, 13]

private abbrev constant (x : A) : PUnit ⟶ A := ↾fun _ ↦ x
private def units (i : Fin 2) : (PUnit ⟶ A)ˣ where
  val := constant (unitValue i)
  inv := constant (invValue i)
  val_inv := ConcreteCategory.hom_ext _ _ fun _ ↦
    (by decide : ∀ i, unitValue i * invValue i = 1) i
  inv_val := ConcreteCategory.hom_ext _ _ fun _ ↦
    (by decide : ∀ i, invValue i * unitValue i = 1) i

private theorem scalarZero : ∀ m i j l, scalar m i * scalar m j * scalar m l = 0 := by decide
private theorem epsilonZero : ∀ m i j l,
    (scalar m i * scalar m j) * eps m l +
      (scalar m i * eps m j + eps m i * scalar m j) * scalar m l = 0 := by decide

private def base (m : Bool) : PUnit ⟶ L :=
  lift A 2 2 (fun i ↦ constant (scalar m i)) (fun w ↦ by
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ scalarZero m (w 0) (w 1) (w 2))

private def entry (m : Bool) (i : Fin 2) : PUnit ⟶ E :=
  dualNumberObj.mk (constant (scalar m i)) (constant (eps m i))

private def point (m : Bool) : PUnit ⟶ LE := lift E 2 2 (entry m) (fun w ↦ by
  rw [Fin.prod_univ_three, entry, entry, entry, dualNumberObj.mk_mul_mk, dualNumberObj.mk_mul_mk,
    dualNumberObj.zero_eq_mk]
  congr 1
  · exact ConcreteCategory.hom_ext _ _ fun _ ↦ scalarZero m (w 0) (w 1) (w 2)
  · exact ConcreteCategory.hom_ext _ _ fun _ ↦ epsilonZero m (w 0) (w 1) (w 2))

private theorem pointOver (m : Bool) : point m ≫ map 2 2 aug = base m := by
  apply hom_ext A 2 2
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc, point, lift_coord, entry,
    dualNumberObj.mk_fstHom, base, lift_coord]

private abbrev e := (dualPrescribedFiberRescale (R := R) 2 2 (base false) units).val
private def original : {x : PUnit ⟶ LE // x ≫ map 2 2 aug = base false} :=
  ⟨point false, pointOver false⟩

private abbrev scaledBase : PUnit ⟶ L :=
  lift A 2 2 (fun i ↦ (units i : PUnit ⟶ A) * (base false ≫ coord A 2 2 i)) (fun w ↦ by
    rw [Finset.prod_mul_distrib, prod_coord, mul_zero])

private def moved : {x : PUnit ⟶ LE // x ≫ map 2 2 aug = scaledBase} := by
  refine ⟨point true, (pointOver true).trans ?_⟩
  apply hom_ext A 2 2
  intro i
  unfold scaledBase base
  simp only [lift_coord]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦
    (by decide : ∀ i, scalar true i = unitValue i * scalar false i) i

private def read (p : PUnit ⟶ LE) (i : Fin 2) : A × A :=
  ((p ≫ coord E 2 2 i ≫ dualNumberObj.fstHom A) PUnit.unit,
   (p ≫ coord E 2 2 i ≫ dualNumberObj.sndHom A) PUnit.unit)

private theorem forward (i : Fin 2) : read (e original).val i =
    (unitValue i * scalar false i, unitValue i * eps false i) := by
  unfold read e
  dsimp only [dualPrescribedFiberRescale]
  unfold dualPrescribedFiberEquiv
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, ← Category.assoc,
    lift_coord, dualNumberObj.mk_fstHom, dualNumberObj.mk_sndHom, original, point, entry]
  have h : base false ≫ coord A 2 2 i = constant (scalar false i) := lift_coord A 2 2 _ _ i
  rw [h]
  rfl

private theorem backward (i : Fin 2) : read (e.symm moved).val i =
    (scalar false i, invValue i * eps true i) := by
  unfold read e
  dsimp only [dualPrescribedFiberRescale]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm_apply, Equiv.coe_fn_symm_mk]
  unfold dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, ← Category.assoc, lift_coord,
    dualNumberObj.mk_fstHom, dualNumberObj.mk_sndHom, moved, point, entry]
  have h : base false ≫ coord A 2 2 i = constant (scalar false i) := lift_coord A 2 2 _ _ i
  rw [h]
  rfl

example : read (e original).val 0 = (12, 12) ∧ read (e original).val 1 = (60, 36) :=
  ⟨(forward 0).trans (by decide), (forward 1).trans (by decide)⟩

example : read (e.symm moved).val 0 = (4, 4) ∧
    read (e.symm moved).val 1 = (12, 20) :=
  ⟨(backward 0).trans (by decide), (backward 1).trans (by decide)⟩

end HigherTupleDualRescaleTest
