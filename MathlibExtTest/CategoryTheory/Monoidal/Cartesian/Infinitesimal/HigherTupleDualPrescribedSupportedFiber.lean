/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedSupportedFiber
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-!
The scalar tuple `(3,0)` in `ZMod 27` kills cubic words but has active square `9`.
Thus the pure word imposes no condition on the active epsilon coordinate, whereas
an epsilon coefficient at the other label must be killed by `9`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleDualPrescribedSupportedFiberTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 27
private abbrev R := CommRingObjCat.mk A
private abbrev E := dualNumberObj A
private abbrev T := 𝟙_ Type
private abbrev L := higherInfinitesimalsTuple A 2 2
private abbrev LE := higherInfinitesimalsTuple E 2 2
private abbrev aug : CommRingObjCat.mk E ⟶ R := CommRingObjCat.Hom.mk (dualNumberObj.fstHom A)
private def aval (i : Fin 2) : A := if i = 0 then 3 else 0
private def bval (alt : Bool) (i : Fin 2) : A :=
  if alt then (if i = 0 then 2 else 6) else (if i = 0 then 1 else 3)
private def a (i : Fin 2) : T ⟶ A := ↾fun _ ↦ aval i
private def b (alt : Bool) (i : Fin 2) : T ⟶ A := ↾fun _ ↦ bval alt i

private theorem realWords : ∀ i j l, aval i * aval j * aval l = 0 := by decide
private theorem epsWords : ∀ alt i j l,
    aval i * aval j * bval alt l +
      (aval i * bval alt j + bval alt i * aval j) * aval l = 0 := by decide

private def scalar : T ⟶ L := lift A 2 2 a fun w ↦ by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ realWords (w 0) (w 1) (w 2)

private theorem scalar_coord (i : Fin 2) : scalar ≫ coord A 2 2 i = a i :=
  lift_coord A 2 2 _ _ i

private theorem support (i : Fin 2) (hi : i ≠ 0) : scalar ≫ coord A 2 2 i = 0 := by
  rw [scalar_coord]
  apply ConcreteCategory.hom_ext
  intro t
  change aval i = 0
  simp [aval, hi]

private def entry (alt : Bool) (i : Fin 2) : T ⟶ E := dualNumberObj.mk (a i) (b alt i)
private theorem entryWords (alt : Bool) (w : Fin 3 → Fin 2) : (∏ j, entry alt (w j)) = 0 := by
  rw [Fin.prod_univ_three, entry, entry, entry, dualNumberObj.mk_mul_mk,
    dualNumberObj.mk_mul_mk, dualNumberObj.zero_eq_mk]
  apply congrArg₂ dualNumberObj.mk
  · exact ConcreteCategory.hom_ext _ _ fun _ ↦ realWords (w 0) (w 1) (w 2)
  · exact ConcreteCategory.hom_ext _ _ fun _ ↦ epsWords alt (w 0) (w 1) (w 2)

private def point (alt : Bool) : T ⟶ LE := lift E 2 2 (entry alt) (entryWords alt)
private theorem point_coord (alt : Bool) (i : Fin 2) : point alt ≫ coord E 2 2 i = entry alt i :=
  lift_coord E 2 2 _ _ i
private def supplied (alt : Bool) : {x : T ⟶ LE // x ≫ map 2 2 aug = scalar} :=
  ⟨point alt, hom_ext A 2 2 fun i ↦ by
    rw [Category.assoc, map_coord 2 2 aug i, ← Category.assoc, point_coord, scalar_coord]
    exact dualNumberObj.mk_fstHom _ _⟩

private abbrev e := dualPrescribedFiberEquiv_of_supported (R := R) 1 0 scalar 0 support

private theorem forwardRead (alt : Bool) (i : Fin 2) :
    (e (supplied alt)).val i PUnit.unit = bval alt i := by
  change (point alt ≫ coord E 2 2 i ≫ dualNumberObj.sndHom A) PUnit.unit = _
  rw [← Category.assoc, point_coord, entry, dualNumberObj.mk_sndHom]
  rfl

example : (e (supplied false)).val 0 PUnit.unit = 1 ∧ (e (supplied false)).val 1 PUnit.unit = 3 ∧
    (e (supplied true)).val 0 PUnit.unit = 2 ∧ (e (supplied true)).val 1 PUnit.unit = 6 := by
  rw [forwardRead, forwardRead, forwardRead, forwardRead]
  decide

private theorem activeEq : ∀ alt, (3 : A) * aval 0 ^ 2 * bval alt 0 = 0 := by decide
private theorem otherEq : ∀ alt i, i ≠ (0 : Fin 2) → aval 0 ^ 2 * bval alt i = 0 := by decide

private def directions (alt : Bool) :
    {v : Fin 2 → (T ⟶ A) // (3 : T ⟶ A) * (scalar ≫ coord A 2 2 0)^2 * v 0 = 0 ∧
      ∀ i ≠ (0 : Fin 2), (scalar ≫ coord A 2 2 0)^2 * v i = 0} :=
  ⟨b alt, by
    rw [scalar_coord]
    exact ⟨ConcreteCategory.hom_ext _ _ fun _ ↦ activeEq alt,
      fun i hi ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ otherEq alt i hi⟩⟩

private theorem inverseEntry (alt : Bool) (i : Fin 2) :
    (e.symm (directions alt)).val ≫ coord E 2 2 i = entry alt i := by
  unfold e dualPrescribedFiberEquiv_of_supported
  simp only [Equiv.symm_trans_apply, Equiv.subtypeEquivRight_symm_apply]
  unfold dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord, directions, entry]
  exact congrArg (fun c ↦ dualNumberObj.mk c (b alt i)) (scalar_coord i)

private theorem inverseRead (alt : Bool) (i : Fin 2) :
    ((e.symm (directions alt)).val ≫ coord E 2 2 i ≫ dualNumberObj.sndHom A) PUnit.unit =
      bval alt i := by
  rw [← Category.assoc, inverseEntry, entry, dualNumberObj.mk_sndHom]
  rfl

example :
    ((e.symm (directions false)).val ≫ coord E 2 2 0 ≫ dualNumberObj.fstHom A) PUnit.unit = 3 ∧
    ((e.symm (directions false)).val ≫ coord E 2 2 0 ≫ dualNumberObj.sndHom A) PUnit.unit = 1 ∧
    ((e.symm (directions false)).val ≫ coord E 2 2 1 ≫ dualNumberObj.sndHom A) PUnit.unit = 3 ∧
    ((e.symm (directions true)).val ≫ coord E 2 2 0 ≫ dualNumberObj.sndHom A) PUnit.unit = 2 ∧
    ((e.symm (directions true)).val ≫ coord E 2 2 1 ≫ dualNumberObj.sndHom A) PUnit.unit = 6 := by
  rw [← Category.assoc, inverseEntry, entry, dualNumberObj.mk_fstHom]
  rw [inverseRead, inverseRead, inverseRead, inverseRead]
  decide

-- The pure multiplier vanishes, but the square in the one-off word does not.
example : (3 : A)^2 ≠ 0 ∧ (3 : A) * 3^2 = 0 := by decide

example : ¬ ∃ x : {x : T ⟶ LE // x ≫ map 2 2 aug = scalar},
    x.val ≫ coord E 2 2 1 ≫ dualNumberObj.sndHom A = 1 := by
  rintro ⟨x, h⟩
  have hc (i : Fin 2) : (x.val ≫ coord E 2 2 i) ≫ dualNumberObj.fstHom A = a i := by
    have h' := congrArg (fun y : T ⟶ L ↦ y ≫ coord A 2 2 i) x.property
    rw [Category.assoc, map_coord 2 2 aug i, ← Category.assoc, scalar_coord] at h'
    exact h'
  let v : T ⟶ A := x.val ≫ coord E 2 2 0 ≫ dualNumberObj.sndHom A
  have first : x.val ≫ coord E 2 2 0 = dualNumberObj.mk (a 0) v := by
    apply dualNumberObj.hom_ext
    · rw [dualNumberObj.mk_fstHom, hc]
    · rw [dualNumberObj.mk_sndHom, Category.assoc]
  have second : x.val ≫ coord E 2 2 1 = dualNumberObj.mk 0 1 := by
    apply dualNumberObj.hom_ext
    · rw [dualNumberObj.mk_fstHom, hc]
      exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    · rw [dualNumberObj.mk_sndHom, Category.assoc, h]
  have mixed := prod_coord E 2 2 x.val (![0, 0, 1] : Fin 3 → Fin 2)
  rw [Fin.prod_univ_three] at mixed
  change (x.val ≫ coord E 2 2 0) * (x.val ≫ coord E 2 2 0) * (x.val ≫ coord E 2 2 1) = 0
    at mixed
  rw [first, second, dualNumberObj.mk_mul_mk, dualNumberObj.mk_mul_mk, mul_one, mul_zero,
    mul_zero, add_zero] at mixed
  have h' := congrArg (fun y : T ⟶ E ↦ y ≫ dualNumberObj.sndHom A) mixed
  rw [dualNumberObj.mk_sndHom, dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom] at h'
  exact (by decide : (9 : A) ≠ 0) (ConcreteCategory.congr_hom h' PUnit.unit)

end HigherTupleDualPrescribedSupportedFiberTests
