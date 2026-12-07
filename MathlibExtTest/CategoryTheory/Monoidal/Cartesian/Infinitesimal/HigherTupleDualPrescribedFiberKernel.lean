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
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber

/-!
The additive and scalar operations on the kernel can be read on actual lifts over
an order-one tuple whose scalar coordinates change across the Boolean stage.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualPrescribedFiberKernelTests

open HigherTupleDualPrescribedFiberTests
  (A R E LE base base_coord a epsVal supplied nativeForward linear_two point point_coord entry)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev S := Bool ⟶ A
private abbrev kernelEquiv := dualPrescribedFiberKernelEquiv (R := R) 1 2 base
private abbrev K := (dualPrescribedWordLinearization (R := R) 1 2 base).ker

private theorem readRow (w : Fin 2 → Fin 2) (t : Bool) :
    (dualPrescribedWordLinearization (R := R) 1 2 base (fun _ ↦ 1) w) t =
      a (w 1) t + a (w 0) t := by
  change ((∑ j, (1 : S) * ∏ l ∈ Finset.univ.erase j, base ≫ coord A 1 2 (w l)) : S) t = _
  rw [linear_two (fun j ↦ base ≫ coord A 1 2 (w j)) (fun _ ↦ 1)]
  simp only [one_mul, base_coord]
  rfl

-- The same all-one direction hits a nonzero mixed row and a zero repeated-label row.
example : (dualPrescribedWordLinearization (R := R) 1 2 base (fun _ ↦ 1) id) true = 2 ∧
    (dualPrescribedWordLinearization (R := R) 1 2 base (fun _ ↦ 1) (fun _ ↦ 0)) true = 0 :=
  ⟨(readRow id true).trans (by decide), (readRow (fun _ ↦ 0) true).trans (by decide)⟩

private def rebuild (x : K) : Bool ⟶ LE := (kernelEquiv.symm x).val

private theorem rebuild_coord (x : K) (i : Fin 2) :
    rebuild x ≫ coord E 1 2 i = dualNumberObj.mk (a i) (x.val i) := by
  unfold rebuild kernelEquiv dualPrescribedFiberKernelEquiv
  simp only [Equiv.symm_trans_apply, Equiv.subtypeEquivRight_symm_apply]
  unfold dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord, base_coord]

private theorem readScalar (x : K) (t : Bool) (i : Fin 2) :
    (rebuild x ≫ coord E 1 2 i ≫ dualNumberObj.fstHom A) t = a i t := by
  rw [← Category.assoc, rebuild_coord, dualNumberObj.mk_fstHom]

private theorem readEps (x : K) (t : Bool) (i : Fin 2) :
    (rebuild x ≫ coord E 1 2 i ≫ dualNumberObj.sndHom A) t = x.val i t := by
  rw [← Category.assoc, rebuild_coord, dualNumberObj.mk_sndHom]

private abbrev v (alt : Bool) := kernelEquiv (supplied alt)

private theorem readInput (alt t : Bool) (i : Fin 2) : (v alt).val i t = epsVal alt t i :=
  nativeForward alt t i

-- The sum in the fiber fixes the first coefficient at 2, not the ambient sum 2 + 2.
example : (rebuild (v false + v true) ≫ coord E 1 2 0 ≫ dualNumberObj.fstHom A) true = 2 ∧
    (rebuild (v false + v true) ≫ coord E 1 2 0 ≫ dualNumberObj.sndHom A) true = 0 ∧
    (rebuild (v false + v true) ≫ coord E 1 2 1 ≫ dualNumberObj.sndHom A) true = 2 := by
  refine ⟨(readScalar _ _ _).trans (by decide), ?_, ?_⟩
  · rw [readEps]
    change (v false).val 0 true + (v true).val 0 true = 0
    rw [readInput, readInput]
    decide
  · rw [readEps]
    change (v false).val 1 true + (v true).val 1 true = 2
    rw [readInput, readInput]
    decide

private def stageScalar : S := ↾fun t ↦ if t then 2 else 3

private theorem readScaled (i : Fin 2) (t : Bool) :
    (rebuild (stageScalar • v true) ≫ coord E 1 2 i ≫ dualNumberObj.sndHom A) t =
      stageScalar t * epsVal true t i := by
  rw [readEps]
  change stageScalar t * (v true).val i t = _
  rw [readInput]

-- A nonconstant scalar at the stage acts by 2 at `true` and 3 at `false`.
example : (rebuild (stageScalar • v true) ≫ coord E 1 2 0 ≫ dualNumberObj.sndHom A) true = 2 ∧
    (rebuild (stageScalar • v true) ≫ coord E 1 2 1 ≫ dualNumberObj.sndHom A) false = 1 ∧
    (rebuild (stageScalar • v true) ≫ coord E 1 2 1 ≫ dualNumberObj.fstHom A) false = 2 :=
  ⟨(readScaled 0 true).trans (by decide), (readScaled 1 false).trans (by decide),
    (readScalar _ _ _).trans (by decide)⟩

private abbrev incl : R ⟶ CommRingObjCat.mk E := CommRingObjCat.Hom.mk (dualNumberObj.inl A)

-- The zero of the kernel corresponds to the native scalar inclusion on tuples.
example : rebuild (0 : K) = base ≫ map 1 2 incl := by
  apply hom_ext E 1 2
  intro i
  rw [rebuild_coord, Category.assoc, map_coord 1 2 incl i, ← Category.assoc, base_coord]
  exact (dualNumberObj.comp_inl _).symm

example : (rebuild (0 : K) ≫ coord E 1 2 1 ≫ dualNumberObj.fstHom A) false = 2 ∧
    (rebuild (0 : K) ≫ coord E 1 2 1 ≫ dualNumberObj.sndHom A) false = 0 :=
  ⟨(readScalar _ _ _).trans (by decide), (readEps _ _ _).trans rfl⟩

private def evenDirection : S := ↾fun _ ↦ 2

private theorem evenWords : ∀ (t : Bool) (i j : Fin 2),
    (2 : A) * a j t + 2 * a i t = 0 := by decide

-- Both epsilon coordinates are supplied before applying the comparison, at each stage.
private def independentKernel : K := by
  refine ⟨fun _ ↦ evenDirection, LinearMap.mem_ker.mpr ?_⟩
  funext w
  change (∑ j, evenDirection * ∏ l ∈ Finset.univ.erase j, base ≫ coord A 1 2 (w l)) = 0
  rw [linear_two (fun j ↦ base ≫ coord A 1 2 (w j)) (fun _ ↦ evenDirection)]
  simp only [base_coord]
  exact ConcreteCategory.hom_ext _ _ fun t ↦ evenWords t (w 0) (w 1)

example : (rebuild independentKernel ≫ coord E 1 2 0 ≫ dualNumberObj.fstHom A) true = 2 ∧
    (rebuild independentKernel ≫ coord E 1 2 0 ≫ dualNumberObj.sndHom A) true = 2 ∧
    (rebuild independentKernel ≫ coord E 1 2 0 ≫ dualNumberObj.fstHom A) false = 0 ∧
    (rebuild independentKernel ≫ coord E 1 2 0 ≫ dualNumberObj.sndHom A) false = 2 :=
  ⟨(readScalar _ _ _).trans (by decide), (readEps _ _ _).trans rfl,
    (readScalar _ _ _).trans (by decide), (readEps _ _ _).trans rfl⟩

-- Ambient addition of the same two entries does not preserve the prescribed scalar.
example : (((point false ≫ coord E 1 2 0) + (point true ≫ coord E 1 2 0)) ≫
    dualNumberObj.fstHom A) true = 0 := by
  rw [point_coord, point_coord, entry, entry, dualNumberObj.mk_add_mk, dualNumberObj.mk_fstHom]
  decide

end HigherTupleDualPrescribedFiberKernelTests
