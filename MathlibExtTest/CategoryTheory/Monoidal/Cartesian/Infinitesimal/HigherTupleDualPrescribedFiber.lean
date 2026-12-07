/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-!
Over the Boolean stage, the scalar tuple switches between `(2,0)` and `(0,2)` in `ZMod 4`.
The mixed equation constrains the coefficient at the other label, not the one at `2`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualPrescribedFiberTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 4
private abbrev R := CommRingObjCat.mk A
private abbrev E := dualNumberObj A
private abbrev L := higherInfinitesimalsTuple A 1 2
private abbrev LE := higherInfinitesimalsTuple E 1 2
private abbrev aug : CommRingObjCat.mk E ⟶ R := CommRingObjCat.Hom.mk (dualNumberObj.fstHom A)

private def active (t : Bool) : Fin 2 := if t then 0 else 1
private def realVal (t : Bool) (i : Fin 2) : A := if i = active t then 2 else 0
private def epsVal (alt t : Bool) (i : Fin 2) : A :=
  if alt then (if i = active t then 3 else 2) else (if i = active t then 1 else 0)

private def a (i : Fin 2) : Bool ⟶ A := ↾fun t ↦ realVal t i
private def b (alt : Bool) (i : Fin 2) : Bool ⟶ A := ↾fun t ↦ epsVal alt t i
private theorem scalarZero : ∀ t i j, realVal t i * realVal t j = 0 := by decide
private theorem epsZero : ∀ alt t i j,
    realVal t i * epsVal alt t j + epsVal alt t i * realVal t j = 0 := by decide

private theorem scalarMul (i j : Fin 2) : a i * a j = 0 :=
  ConcreteCategory.hom_ext _ _ fun t ↦ scalarZero t i j
private theorem epsMul (alt : Bool) (i j : Fin 2) : a i * b alt j + b alt i * a j = 0 :=
  ConcreteCategory.hom_ext _ _ fun t ↦ epsZero alt t i j

private def base : Bool ⟶ L := lift A 1 2 a fun w ↦ by
  rw [Fin.prod_univ_two, scalarMul]

private theorem base_coord (i : Fin 2) : base ≫ coord A 1 2 i = a i := lift_coord A 1 2 _ _ i

private def entry (alt : Bool) (i : Fin 2) : Bool ⟶ E := dualNumberObj.mk (a i) (b alt i)
private theorem words (alt : Bool) (w : Fin 2 → Fin 2) : (∏ j, entry alt (w j)) = 0 := by
  rw [Fin.prod_univ_two, entry, entry, dualNumberObj.mk_mul_mk, scalarMul, epsMul,
    ← dualNumberObj.zero_eq_mk]

private def point (alt : Bool) : Bool ⟶ LE := lift E 1 2 (entry alt) (words alt)
private theorem point_coord (alt : Bool) (i : Fin 2) : point alt ≫ coord E 1 2 i = entry alt i :=
  lift_coord E 1 2 _ _ i

private def supplied (alt : Bool) : {x : Bool ⟶ LE // x ≫ map 1 2 aug = base} :=
  ⟨point alt, hom_ext A 1 2 fun i ↦ by
    rw [Category.assoc, map_coord 1 2 aug i, ← Category.assoc, point_coord, base_coord]
    exact dualNumberObj.mk_fstHom _ _⟩

private abbrev e := dualPrescribedFiberEquiv (R := R) 1 2 base

private theorem nativeForward (alt t : Bool) (i : Fin 2) : (e (supplied alt)).val i t =
    epsVal alt t i := by
  change (point alt ≫ coord E 1 2 i ≫ dualNumberObj.sndHom A) t = _
  rw [← Category.assoc, point_coord, entry, dualNumberObj.mk_sndHom]
  rfl

-- For a binary word, erase a position, not a label.
private theorem linear_two (a b : Fin 2 → (Bool ⟶ A)) :
    (∑ j, b j * ∏ l ∈ Finset.univ.erase j, a l) = b 0 * a 1 + b 1 * a 0 := by
  have zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [Fin.sum_univ_two, zero, one, Finset.prod_singleton, Finset.prod_singleton]

private def independent (alt : Bool) :
    {v : Fin 2 → (Bool ⟶ A) // ∀ w : Fin 2 → Fin 2,
      (∑ j, v (w j) * ∏ l ∈ Finset.univ.erase j, base ≫ coord A 1 2 (w l)) = 0} :=
  ⟨b alt, fun w ↦ by
    simp only [base_coord]
    rw [linear_two, add_comm, mul_comm (b alt (w 1))]
    exact epsMul alt (w 0) (w 1)⟩

private theorem inverseEntry (alt : Bool) (i : Fin 2) :
    (e.symm (independent alt)).val ≫ coord E 1 2 i = entry alt i := by
  unfold e dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord, base_coord, independent, entry]

example : (e (supplied false)).val 0 true = 1 ∧ (e (supplied true)).val 0 true = 3 ∧
    (e (supplied false)).val 0 false = 0 ∧ (e (supplied true)).val 0 false = 2 := by
  rw [nativeForward, nativeForward, nativeForward, nativeForward]
  decide

private theorem nativeInverse (alt t : Bool) (i : Fin 2) :
    ((e.symm (independent alt)).val ≫ coord E 1 2 i ≫ dualNumberObj.fstHom A) t = realVal t i ∧
    ((e.symm (independent alt)).val ≫ coord E 1 2 i ≫ dualNumberObj.sndHom A) t =
      epsVal alt t i := by
  rw [← Category.assoc, inverseEntry, entry, dualNumberObj.mk_fstHom,
    ← Category.assoc, inverseEntry, entry, dualNumberObj.mk_sndHom]
  exact ⟨rfl, rfl⟩

example :
    ((e.symm (independent false)).val ≫ coord E 1 2 0 ≫ dualNumberObj.fstHom A) true = 2 ∧
    ((e.symm (independent false)).val ≫ coord E 1 2 0 ≫ dualNumberObj.sndHom A) true = 1 ∧
    ((e.symm (independent true)).val ≫ coord E 1 2 0 ≫ dualNumberObj.sndHom A) true = 3 ∧
    ((e.symm (independent true)).val ≫ coord E 1 2 0 ≫ dualNumberObj.fstHom A) false = 0 ∧
    ((e.symm (independent true)).val ≫ coord E 1 2 0 ≫ dualNumberObj.sndHom A) false = 2 :=
  ⟨(nativeInverse false true 0).1.trans (by decide),
   (nativeInverse false true 0).2.trans (by decide),
   (nativeInverse true true 0).2.trans (by decide),
   (nativeInverse true false 0).1.trans (by decide),
   (nativeInverse true false 0).2.trans (by decide)⟩

-- At `true` the would-be mixed product has epsilon coefficient `2`, so it is not zero.
example : ¬ ∃ x : {x : Bool ⟶ LE // x ≫ map 1 2 aug = base},
    ∀ i, x.val ≫ coord E 1 2 i ≫ dualNumberObj.sndHom A = 1 := by
  rintro ⟨x, h⟩
  have hc (i : Fin 2) : (x.val ≫ coord E 1 2 i) ≫ dualNumberObj.fstHom A = a i := by
    have hx := congrArg (fun p : Bool ⟶ L ↦ p ≫ coord A 1 2 i) x.property
    rw [Category.assoc, map_coord 1 2 aug i, ← Category.assoc, base_coord] at hx
    exact hx
  have entries (i : Fin 2) : x.val ≫ coord E 1 2 i = dualNumberObj.mk (a i) 1 := by
    apply dualNumberObj.hom_ext (hc i)
    rw [dualNumberObj.mk_sndHom, Category.assoc, h i]
  have mixed := prod_coord E 1 2 x.val (fun i : Fin 2 ↦ i)
  rw [Fin.prod_univ_two, entries, entries, dualNumberObj.mk_mul_mk] at mixed
  have failure := congrArg (fun p : Bool ⟶ E ↦ p ≫ dualNumberObj.sndHom A) mixed
  rw [dualNumberObj.mk_sndHom, dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom] at failure
  exact (by decide : (2 : A) ≠ 0) (ConcreteCategory.congr_hom failure true)

end HigherTupleDualPrescribedFiberTests
