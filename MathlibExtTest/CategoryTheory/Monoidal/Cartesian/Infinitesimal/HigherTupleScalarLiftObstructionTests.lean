/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleScalarLiftObstruction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! A mixed coefficient can be dropped on the scalar locus but obstructs a pair of axes. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open higherInfinitesimalsTuple.MixedTerm
open scoped CommRingObj RingObj

namespace HigherTupleScalarLiftTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

local notation "K" => ZMod 2
local notation "E" => TrivSqZeroExt K K
local notation "Source" => TrivSqZeroExt E E
local notation "Target" => TrivSqZeroExt K (K × K)
local notation "firstAxis" => (TrivSqZeroExt.inr (1, 0) : Target)
local notation "secondAxis" => (TrivSqZeroExt.inr (0, 1) : Target)

private def actual : CommRingObjCat.mk Source ⟶ CommRingObjCat.mk Target where
  hom := ↾drop
  isRingHom :=
    { zero_hom := by apply ConcreteCategory.hom_ext; exact fun _ ↦ drop.map_zero
      one_hom := by apply ConcreteCategory.hom_ext; exact fun _ ↦ drop.map_one
      add_hom := by apply ConcreteCategory.hom_ext; exact fun p ↦ drop.map_add p.1 p.2
      mul_hom := by apply ConcreteCategory.hom_ext; exact fun p ↦ drop.map_mul p.1 p.2 }

private def scalar : Source := ⟨⟨0, 1⟩, ⟨1, 1⟩⟩
private theorem scalar_sq : scalar * scalar = 0 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> rfl

private def targetScalar : Target := TrivSqZeroExt.inr (1, 1)
private def scalarInput : PUnit ⟶ higherInfinitesimalsTuple Source 1 1 :=
  lift Source 1 1 (fun _ ↦ ↾fun _ ↦ scalar) (fun w ↦ by
    rw [Fin.prod_univ_two]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ scalar_sq))

-- The original scalar lift retains both linear coefficients, while the mixed one is erased.
example : coord Target 1 1 0 (map 1 1 actual (scalarInput PUnit.unit)) = targetScalar := by
  have hs : coord Source 1 1 0 (scalarInput PUnit.unit) = scalar :=
    ConcreteCategory.congr_hom (lift_coord Source 1 1 _ _ 0) PUnit.unit
  have ht : coord Target 1 1 0 (map 1 1 actual (scalarInput PUnit.unit)) =
      drop (coord Source 1 1 0 (scalarInput PUnit.unit)) :=
    ConcreteCategory.congr_hom (map_coord 1 1 actual 0) (scalarInput PUnit.unit)
  rw [ht, hs]
  rfl

private def axes (i : Fin 2) : Target := TrivSqZeroExt.inr (![ (1, 0), (0, 1)] i)
private def pairInput : PUnit ⟶ higherInfinitesimalsTuple Target 1 2 :=
  lift Target 1 2 (fun i ↦ ↾fun _ ↦ axes i) (fun w ↦ by
    rw [Fin.prod_univ_two]
    apply ConcreteCategory.hom_ext
    intro t
    change axes (w 0) * axes (w 1) = 0
    exact TrivSqZeroExt.inr_mul_inr _ _ _)

private theorem read_pair (i : Fin 2) : coord Target 1 2 i (pairInput PUnit.unit) = axes i :=
  ConcreteCategory.congr_hom (lift_coord Target 1 2 _ _ i) PUnit.unit

example : coord Target 1 2 0 (pairInput PUnit.unit) = firstAxis ∧
    coord Target 1 2 1 (pairInput PUnit.unit) = secondAxis := ⟨read_pair 0, read_pair 1⟩

-- Reading the mixed coefficient works for any proposed source point, with no chosen lift.
example : pairInput PUnit.unit ∉ Set.range (map 1 2 actual) := by
  rintro ⟨z, hz⟩
  let a := coord Source 1 2 0 z
  let b := coord Source 1 2 1 z
  have h (i : Fin 2) : drop (coord Source 1 2 i z) = axes i := by
    have hi : coord Target 1 2 i (map 1 2 actual z) = drop (coord Source 1 2 i z) :=
      ConcreteCategory.congr_hom (map_coord 1 2 actual i) z
    exact hi.symm.trans ((congrArg (coord Target 1 2 i) hz).trans (read_pair i))
  have h0 : drop a = firstAxis := h 0
  have h1 : drop b = secondAxis := h 1
  have a00 : a.fst.fst = 0 := congrArg TrivSqZeroExt.fst h0
  have a10 : a.fst.snd = 1 := congrArg (fun t : Target ↦ t.snd.1) h0
  have a01 : a.snd.fst = 0 := congrArg (fun t : Target ↦ t.snd.2) h0
  have b00 : b.fst.fst = 0 := congrArg TrivSqZeroExt.fst h1
  have b10 : b.fst.snd = 0 := congrArg (fun t : Target ↦ t.snd.1) h1
  have b01 : b.snd.fst = 1 := congrArg (fun t : Target ↦ t.snd.2) h1
  have hmix : (a * b).snd.snd = (1 : ZMod 2) := by
    simp [TrivSqZeroExt.snd_mul, smul_eq_mul, a00, a10, a01, b00, b10, b01]
  have hab := prod_coord Source 1 2 (𝟙 (higherInfinitesimalsTuple Source 1 2)) ![0, 1]
  simp only [Category.id_comp] at hab
  have hw : (∏ j : Fin 2, coord Source 1 2 ((![0, 1] : Fin 2 → Fin 2) j)) = 0 := hab
  rw [Fin.prod_univ_two] at hw
  have hz' : a * b = 0 := ConcreteCategory.congr_hom hw z
  simp [hz'] at hmix

-- The general surjectivity and non-surjectivity result applies to the same bundled ring map.
example : Function.Surjective actual.hom ∧ Function.Surjective (map 1 1 actual) ∧
    ¬ Function.Surjective (map 1 2 actual) :=
  surjective_scalar_not_joint (PointwiseRingTest.typeCommRingObj Source)
    (PointwiseRingTest.typeCommRingObj Target) actual (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)

end HigherTupleScalarLiftTest
