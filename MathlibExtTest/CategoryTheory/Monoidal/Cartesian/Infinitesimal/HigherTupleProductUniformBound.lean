/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DualNumber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Fixed-order tuples versus unbounded nilpotence in products

Each residue of the family of twos dies under some power, but no single power kills the
family. In contrast, a tuple with a uniform quartic word bound lifts over this same product;
its projections are read after the native augmentation.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleProductUniformBoundTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev B (j : ℕ) := ZMod (2 ^ (j + 1))
private abbrev A := (j : ℕ) → B j
private abbrev P := 𝟙_ Type
private def twoFamily : A := fun _ ↦ 2

example (j : ℕ) : IsNilpotent (twoFamily j) := by
  refine ⟨j + 1, ?_⟩
  simpa only [twoFamily, Nat.cast_pow, Nat.cast_two] using ZMod.natCast_self (2 ^ (j + 1))

example : ¬ IsNilpotent twoFamily := by
  rintro ⟨m, vanish⟩
  have h : (2 : B m) ^ m = 0 := congrFun vanish m
  have hcast : ((2 ^ m : ℕ) : B m) = 0 := by rwa [Nat.cast_pow, Nat.cast_two]
  have hdvd : 2 ^ (m + 1) ∣ 2 ^ m := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  exact Nat.not_succ_le_self m ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd)

private def dataAt (j : ℕ) (i : Fin 2) : B j × B j :=
  if j = 3 then ![(2, 4), (4, 2)] i
  else if j = 2 then ![(6, 1), (2, 3)] i else 0

private def scalar (i : Fin 2) : P ⟶ A := ↾fun _ j ↦ (dataAt j i).1
private def epsilon (i : Fin 2) : P ⟶ A := ↾fun _ j ↦ (dataAt j i).2
private abbrev D := dualNumberObj A
private def entry (i : Fin 2) : P ⟶ D := dualNumberObj.mk (scalar i) (epsilon i)

private def multiply (j : ℕ) (x y : B j × B j) : B j × B j :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

private theorem quartic (j : ℕ) (a b c d : Fin 2) :
    multiply j (multiply j (multiply j (dataAt j a) (dataAt j b)) (dataAt j c))
      (dataAt j d) = 0 := by
  by_cases hj : j = 3
  · subst j
    exact (by decide : ∀ a b c d,
      multiply 3 (multiply 3 (multiply 3 (dataAt 3 a) (dataAt 3 b)) (dataAt 3 c)) (dataAt 3 d) = 0)
      a b c d
  by_cases hk : j = 2
  · subst j
    exact (by decide : ∀ a b c d,
      multiply 2 (multiply 2 (multiply 2 (dataAt 2 a) (dataAt 2 b)) (dataAt 2 c)) (dataAt 2 d) = 0)
      a b c d
  simp only [multiply, dataAt, ite_eq_right hj, ite_eq_right hk]
  exact Prod.ext (by simp) (by simp)

private theorem words (w : Fin 4 → Fin 2) : (∏ l, entry (w l)) = 0 := by
  rw [Fin.prod_univ_four]
  simp only [entry, dualNumberObj.mk_mul_mk, dualNumberObj.zero_eq_mk]
  apply dualNumberObj.hom_ext
  · simp only [dualNumberObj.mk_fstHom]
    exact ConcreteCategory.ext_apply fun _ ↦ funext fun j ↦
      congrArg Prod.fst (quartic j (w 0) (w 1) (w 2) (w 3))
  · simp only [dualNumberObj.mk_sndHom]
    exact ConcreteCategory.ext_apply fun _ ↦ funext fun j ↦
      congrArg Prod.snd (quartic j (w 0) (w 1) (w 2) (w 3))

private def point : P ⟶ higherInfinitesimalsTuple D 3 2 := lift D 3 2 entry words
private abbrev aug : CommRingObjCat.mk D ⟶ CommRingObjCat.mk A := ⟨dualNumberObj.fstHom A⟩
private def project (j : ℕ) : CommRingObjCat.mk A ⟶ CommRingObjCat.mk (B j) where
  hom := ↾fun x ↦ x j
  isRingHom :=
    { zero_hom := ConcreteCategory.ext_apply fun _ ↦ rfl
      one_hom := ConcreteCategory.ext_apply fun _ ↦ rfl
      add_hom := ConcreteCategory.ext_apply fun _ ↦ rfl
      mul_hom := ConcreteCategory.ext_apply fun _ ↦ rfl }

private def factorPoint (j : ℕ) : P ⟶ higherInfinitesimalsTuple (B j) 3 2 :=
  (point ≫ map 3 2 aug) ≫ map 3 2 (project j)

private theorem read_factor (j : ℕ) (i : Fin 2) :
    (factorPoint j ≫ coord (B j) 3 2 i) PUnit.unit = (dataAt j i).1 := by
  have hproj := map_coord (k := 3) (n := 2) (project j) i
  have haug := map_coord (k := 3) (n := 2) aug i
  have hbase : (point ≫ map 3 2 aug) ≫ coord A 3 2 i = (point ≫ coord D 3 2 i) ≫ aug.hom := by
    rw [Category.assoc, haug, Category.assoc]
  have hpoint : (point ≫ coord D 3 2 i) ≫ aug.hom = scalar i := by
    rw [point, lift_coord, entry]
    exact dualNumberObj.mk_fstHom _ _
  unfold factorPoint
  rw [Category.assoc (point ≫ map 3 2 aug), hproj, ← Category.assoc, hbase, hpoint]
  rfl

example : ((point ≫ coord D 3 2 1 ≫ dualNumberObj.sndHom A) PUnit.unit) 2 = 3 ∧
    (factorPoint 2 ≫ coord (B 2) 3 2 0) PUnit.unit = 6 ∧
    (factorPoint 3 ≫ coord (B 3) 3 2 0) PUnit.unit = 2 ∧
    ((factorPoint 3 ≫ coord (B 3) 3 2 0) PUnit.unit) ^ 3 = 8 := by
  rw [← Category.assoc, point, lift_coord, entry, dualNumberObj.mk_sndHom]
  simp only [read_factor]
  exact ⟨rfl, rfl, rfl, by decide⟩

end HigherTupleProductUniformBoundTest
