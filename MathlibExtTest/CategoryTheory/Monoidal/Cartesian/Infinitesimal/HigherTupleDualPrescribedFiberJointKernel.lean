/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiberKernel
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation

/-!
Over `ZMod 16` the prescribed scalar tuple `(2,6)` has both labels nonzero. The pure
quartic words impose no epsilon condition, but the word `(0,0,0,1)` couples the
coefficients of both labels and detects a change in their relative parity.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualPrescribedFiberJointKernelTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev R := CommRingObjCat.mk A
private abbrev E := dualNumberObj A
private abbrev T := 𝟙_ Type
private abbrev S := T ⟶ A
private abbrev L := higherInfinitesimalsTuple A 3 2
private abbrev LE := higherInfinitesimalsTuple E 3 2
private abbrev aug : CommRingObjCat.mk E ⟶ R := CommRingObjCat.Hom.mk (dualNumberObj.fstHom A)

private def aval : Fin 2 → A := ![2, 6]
private def good (alt : Bool) : Fin 2 → A := if alt then ![5, 7] else ![1, 3]
private def bad : Fin 2 → A := ![1, 2]
private def c (x : A) : S := ↾fun _ ↦ x
private def a (i : Fin 2) : S := c (aval i)
private def direction (v : Fin 2 → A) (i : Fin 2) : S := c (v i)

private theorem scalarWords : ∀ i j k l, aval i * aval j * aval k * aval l = 0 := by decide

private def base : T ⟶ L := lift A 3 2 a fun w ↦ by
  rw [Fin.prod_univ_four]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ scalarWords (w 0) (w 1) (w 2) (w 3)

private theorem base_coord (i : Fin 2) : base ≫ coord A 3 2 i = a i := lift_coord A 3 2 _ _ i

private def coeff (v : Fin 2 → A) (i j k l : Fin 2) : A :=
  v i * (aval j * aval k * aval l) + v j * (aval i * aval k * aval l) +
    v k * (aval i * aval j * aval l) + v l * (aval i * aval j * aval k)

private theorem goodCoeffs : ∀ alt i j k l, coeff (good alt) i j k l = 0 := by decide

private theorem linearFour (v x : Fin 4 → S) :
    (∑ j, v j * ∏ l ∈ Finset.univ.erase j, x l) =
      v 0 * (x 1 * x 2 * x 3) + v 1 * (x 0 * x 2 * x 3) +
        v 2 * (x 0 * x 1 * x 3) + v 3 * (x 0 * x 1 * x 2) := by
  have h0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have h1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have h2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have h3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  simp [mul_assoc]

private abbrev linear := dualPrescribedWordLinearization (R := R) 3 2 base
private abbrev K := linear.ker
private def readWord (v : Fin 2 → A) (w : Fin 4 → Fin 2) : A :=
  (linear (direction v) w) PUnit.unit

private theorem readWord_eq (v : Fin 2 → A) (w : Fin 4 → Fin 2) :
    readWord v w = coeff v (w 0) (w 1) (w 2) (w 3) := by
  change ((∑ j, direction v (w j) * ∏ l ∈ Finset.univ.erase j, base ≫ coord A 3 2 (w l)) : S)
    PUnit.unit = _
  rw [linearFour (fun j ↦ direction v (w j)) (fun l ↦ base ≫ coord A 3 2 (w l))]
  simp only [base_coord]
  rfl

private def goodKernel (alt : Bool) : K := by
  refine ⟨direction (good alt), LinearMap.mem_ker.mpr ?_⟩
  funext w
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  exact (readWord_eq _ w).trans (goodCoeffs alt (w 0) (w 1) (w 2) (w 3))

example : goodKernel false ≠ goodKernel true := by
  intro h
  have h0 := congrArg (fun v : K ↦ v.val 0 PUnit.unit) h
  exact (by decide : good false 0 ≠ good true 0) h0

private def mixed : Fin 4 → Fin 2 := ![0, 0, 0, 1]

-- In the repeated-label mixed word, changing either parity can give the nonzero value 8.
example :
    (readWord (good false) mixed, readWord (good true) mixed,
      readWord bad (fun _ ↦ 0), readWord bad (fun _ ↦ 1), readWord bad mixed,
      readWord ![2, 3] mixed) = (0, 0, 0, 0, 8, 8) := by
  simp only [readWord_eq]
  decide

example : direction bad ∉ K := by
  intro h
  have hz := LinearMap.mem_ker.mp h
  have hm := congrArg (fun z : (Fin 4 → Fin 2) → S ↦ z mixed PUnit.unit) hz
  change readWord bad mixed = 0 at hm
  rw [readWord_eq] at hm
  exact (by decide : coeff bad (mixed 0) (mixed 1) (mixed 2) (mixed 3) ≠ 0) hm

private def entry (alt : Bool) (i : Fin 2) : T ⟶ E :=
  dualNumberObj.mk (a i) (direction (good alt) i)

private theorem epsProduct : ∀ alt i j k l,
    aval i * aval j * aval k * good alt l +
      (aval i * aval j * good alt k + (aval i * good alt j + good alt i * aval j) * aval k) *
        aval l = 0 := by decide

private theorem entryWords (alt : Bool) (w : Fin 4 → Fin 2) : (∏ j, entry alt (w j)) = 0 := by
  rw [Fin.prod_univ_four, entry, entry, entry, entry, dualNumberObj.mk_mul_mk,
    dualNumberObj.mk_mul_mk, dualNumberObj.mk_mul_mk, dualNumberObj.zero_eq_mk]
  apply congrArg₂ dualNumberObj.mk
  · exact ConcreteCategory.hom_ext _ _ fun _ ↦ scalarWords (w 0) (w 1) (w 2) (w 3)
  · exact ConcreteCategory.hom_ext _ _ fun _ ↦ epsProduct alt (w 0) (w 1) (w 2) (w 3)

private def point (alt : Bool) : T ⟶ LE := lift E 3 2 (entry alt) (entryWords alt)
private theorem point_coord (alt : Bool) (i : Fin 2) : point alt ≫ coord E 3 2 i = entry alt i :=
  lift_coord E 3 2 _ _ i

private def supplied (alt : Bool) : {x : T ⟶ LE // x ≫ map 3 2 aug = base} :=
  ⟨point alt, hom_ext A 3 2 fun i ↦ by
    rw [Category.assoc, map_coord 3 2 aug i, ← Category.assoc, point_coord, base_coord]
    exact dualNumberObj.mk_fstHom _ _⟩

private abbrev e := dualPrescribedFiberEquiv (R := R) 3 2 base

private theorem readForward (alt : Bool) (i : Fin 2) :
    (e (supplied alt)).val i PUnit.unit = good alt i := by
  change (point alt ≫ coord E 3 2 i ≫ dualNumberObj.sndHom A) PUnit.unit = _
  rw [← Category.assoc, point_coord, entry, dualNumberObj.mk_sndHom]
  rfl

example : ((e (supplied false)).val 0 PUnit.unit, (e (supplied false)).val 1 PUnit.unit,
    (e (supplied true)).val 0 PUnit.unit, (e (supplied true)).val 1 PUnit.unit) =
    (1, 3, 5, 7) := by
  rw [readForward, readForward, readForward, readForward]
  decide

private def independent (alt : Bool) :
    {v : Fin 2 → S // ∀ w : Fin 4 → Fin 2,
      (∑ j, v (w j) * ∏ l ∈ Finset.univ.erase j, base ≫ coord A 3 2 (w l)) = 0} :=
  ⟨(goodKernel alt).val, fun w ↦ congrFun (LinearMap.mem_ker.mp (goodKernel alt).property) w⟩

private theorem inverseEntry (alt : Bool) (i : Fin 2) :
    (e.symm (independent alt)).val ≫ coord E 3 2 i = entry alt i := by
  unfold e dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord, base_coord, independent, goodKernel, entry]

private def readInverse (alt : Bool) (i : Fin 2) : A × A :=
  ((e.symm (independent alt)).val ≫ coord E 3 2 i) PUnit.unit

private theorem readInverse_eq (alt : Bool) (i : Fin 2) :
    readInverse alt i = (aval i, good alt i) :=
  (ConcreteCategory.congr_hom (inverseEntry alt i) PUnit.unit).trans rfl

example : (readInverse false 0, readInverse false 1, readInverse true 0, readInverse true 1) =
    ((2, 1), (6, 3), (2, 5), (6, 7)) := by
  simp only [readInverse_eq]
  decide

end HigherTupleDualPrescribedFiberJointKernelTests
