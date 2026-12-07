/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleMonicPullback
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
The diagonal of `ZMod 8` reflects the order-two equations of the tuple `(2,6)`.
Its shorter mixed product is `4`, and a target tuple with a nondiagonal coordinate
need not lie in the image of the tuple map.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace HigherTupleMonicPullbackTest

open higherInfinitesimalsTuple

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 8
private abbrev B := A × A
private abbrev R := CommRingObjCat.mk A
private abbrev S := CommRingObjCat.mk B
private abbrev T := 𝟙_ Type
private abbrev D (U : Type) [CommRing U] := higherInfinitesimalsTuple U 2 2

private def diagonal : R ⟶ S where
  hom := ↾fun a ↦ (a, a)
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      add_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      mul_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

private instance : Mono diagonal.hom :=
  (mono_iff_injective diagonal.hom).mpr fun _ _ h ↦ congrArg Prod.fst h

local notation "inclusion[" U "]" =>
  (polynomialLocus.ι U (Int.castRingHom (𝟙_ Type ⟶ U)) (higherInfinitesimalEquations 2 2) :
    D U ⟶ ∏ᶜ fun _ : Fin 2 ↦ U)

private def valAt (i : Fin 2) : A := if i = 0 then 2 else 6
private def entry (i : Fin 2) : T ⟶ A := ↾fun _ ↦ valAt i
private def targetEntry (i : Fin 2) : T ⟶ B := ↾fun _ ↦ (valAt i, valAt i)
private def offEntry (i : Fin 2) : T ⟶ B := ↾fun _ ↦ if i = 0 then (2, 0) else (6, 6)

private theorem index (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide

private theorem cubics (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_three]
  change valAt (word 0) * valAt (word 1) * valAt (word 2) = 0
  rcases index (word 0) with h₀ | h₀ <;> rcases index (word 1) with h₁ | h₁ <;>
    rcases index (word 2) with h₂ | h₂ <;> rw [h₀, h₁, h₂] <;> decide

private theorem targetCubics (word : Fin 3 → Fin 2) : (∏ j, targetEntry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_three]
  change (valAt (word 0), valAt (word 0)) * (valAt (word 1), valAt (word 1)) *
    (valAt (word 2), valAt (word 2)) = (0 : B)
  rcases index (word 0) with h₀ | h₀ <;> rcases index (word 1) with h₁ | h₁ <;>
    rcases index (word 2) with h₂ | h₂ <;> rw [h₀, h₁, h₂] <;> decide

private theorem offCubics (word : Fin 3 → Fin 2) : (∏ j, offEntry (word j)) = 0 := by
  rw [Fin.prod_univ_three]
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rcases index (word 0) with h₀ | h₀ <;> rcases index (word 1) with h₁ | h₁ <;>
    rcases index (word 2) with h₂ | h₂ <;> rw [h₀, h₁, h₂] <;> decide

private def sourcePoint : T ⟶ D A := lift A 2 2 entry cubics
private def targetPoint : T ⟶ D B := lift B 2 2 targetEntry targetCubics
private def offPoint : T ⟶ D B := lift B 2 2 offEntry offCubics
private def powerPoint : T ⟶ ∏ᶜ fun _ : Fin 2 ↦ A := Limits.Pi.lift entry
private abbrev powerMap := Limits.Pi.map fun _ : Fin 2 ↦ diagonal.hom

private theorem sourceRead (i : Fin 2) : (sourcePoint ≫ coord A 2 2 i) PUnit.unit = valAt i :=
  ConcreteCategory.congr_hom (lift_coord A 2 2 entry cubics i) PUnit.unit

private theorem targetRead (i : Fin 2) :
    (targetPoint ≫ coord B 2 2 i) PUnit.unit = (valAt i, valAt i) :=
  ConcreteCategory.congr_hom (lift_coord B 2 2 targetEntry targetCubics i) PUnit.unit

-- Compute the two native loci independently: the mixed product has not been killed.
example : (sourcePoint ≫ coord A 2 2 0) PUnit.unit = 2 ∧
    (sourcePoint ≫ coord A 2 2 1) PUnit.unit = 6 ∧
    (sourcePoint ≫ coord A 2 2 0) PUnit.unit * (sourcePoint ≫ coord A 2 2 1) PUnit.unit = 4 := by
  rw [sourceRead, sourceRead]
  decide

example : (targetPoint ≫ coord B 2 2 0) PUnit.unit *
    (targetPoint ≫ coord B 2 2 1) PUnit.unit = (4, 4) := by
  rw [targetRead, targetRead]
  decide

private theorem compatible : targetPoint ≫ inclusion[B] = powerPoint ≫ powerMap := by
  apply Limits.Pi.hom_ext
  intro i
  simp only [Category.assoc, Limits.Pi.map_π, powerPoint, Limits.Pi.lift_comp_π_assoc]
  change targetPoint ≫ coord B 2 2 i = entry i ≫ diagonal.hom
  rw [targetPoint, lift_coord]
  rfl

-- The pullback lift of the supplied compatible pair is the independently constructed point.
example : (isPullback_map_of_mono 2 2 diagonal).lift targetPoint powerPoint compatible =
    sourcePoint := by
  apply hom_ext A 2 2
  intro i
  change (_ ≫ inclusion[A]) ≫ Limits.Pi.π _ i = sourcePoint ≫ coord A 2 2 i
  have hleg := IsPullback.lift_snd (isPullback_map_of_mono 2 2 diagonal)
    targetPoint powerPoint compatible
  exact (congrArg (fun f ↦ f ≫ Limits.Pi.π _ i) hleg).trans
    ((Limits.Pi.lift_comp_π entry i).trans (lift_coord A 2 2 entry cubics i).symm)

example : ¬ ∃ p : T ⟶ D A, p ≫ map 2 2 diagonal = offPoint := by
  rintro ⟨p, h⟩
  have hc := congrArg (fun q : T ⟶ D B ↦ q ≫ coord B 2 2 0) h
  rw [Category.assoc, map_coord, ← Category.assoc, offPoint, lift_coord] at hc
  have hp := ConcreteCategory.congr_hom hc PUnit.unit
  let a := (p ≫ coord A 2 2 0) PUnit.unit
  change (a, a) = ((2, 0) : B) at hp
  exact (by decide : (2 : A) ≠ 0) ((congrArg Prod.fst hp).symm.trans (congrArg Prod.snd hp))

end HigherTupleMonicPullbackTest
