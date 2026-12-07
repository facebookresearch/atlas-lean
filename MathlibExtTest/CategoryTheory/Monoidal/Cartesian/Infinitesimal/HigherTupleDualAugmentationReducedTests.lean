/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualAugmentationReduced
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-! Over `ZMod 5`, unequal epsilon coordinates lift the zero tuple. Over the dual
numbers of `ZMod 2`, two individually square-zero entries have a nonzero mixed word. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace HigherTupleDualAugmentationReducedTests

open higherInfinitesimalsTuple

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev P := 𝟙_ Type
private abbrev ring (A : Type) [CommRing A] := CommRingObjCat.mk A
private abbrev dual (A : Type) [CommRing A] := CommRingObjCat.mk (dualNumberObj A)
private abbrev locus (A : Type) [CommRingObj A] := higherInfinitesimalsTuple A 1 2

local notation "inc[" A "]" =>
  (polynomialLocus.ι A (Int.castRingHom (𝟙_ Type ⟶ A)) (higherInfinitesimalEquations 1 2) :
    locus A ⟶ ∏ᶜ fun _ : Fin 2 ↦ A)

private def aug (A : Type) [CommRing A] : dual A ⟶ ring A := ⟨dualNumberObj.fstHom A⟩

private abbrev F := ZMod 5
private def good (i : Fin 2) : P ⟶ dualNumberObj F :=
  dualNumberObj.mk 0 (↾fun _ ↦ if i = 0 then (2 : F) else 4)

private theorem goodWords (w : Fin 2 → Fin 2) : (∏ j, good (w j)) = 0 := by
  rw [Fin.prod_univ_two, good, good, dualNumberObj.mk_mul_mk]
  simp only [mul_zero, zero_mul, add_zero, ← dualNumberObj.zero_eq_mk]

private def goodLift : P ⟶ locus (dualNumberObj F) := lift _ 1 2 good goodWords

private def zeroTarget : P ⟶ locus F :=
  lift F 1 2 (fun _ ↦ 0) fun w ↦ by rw [Fin.prod_univ_two]; exact zero_mul _

example : ¬ Mono (aug F).hom := by
  intro h
  have e := (mono_iff_injective (aug F).hom).1 h
    (a₁ := ((0, 2) : F × F)) (a₂ := ((0, 4) : F × F)) rfl
  exact (by decide : (2 : F) ≠ 4) (congrArg Prod.snd e)

example : goodLift ≫ inc[dualNumberObj F] = Pi.lift good := by
  apply Pi.hom_ext
  intro i
  exact (Category.assoc goodLift (inc[dualNumberObj F]) (Pi.π _ i)).trans
    ((lift_coord _ 1 2 good goodWords i).trans (Pi.lift_comp_π good i).symm)

example : goodLift ≫ map 1 2 (aug F) = zeroTarget := by
  apply hom_ext F 1 2
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc]
  change (goodLift ≫ coord (dualNumberObj F) 1 2 i) ≫ dualNumberObj.fstHom F =
    zeroTarget ≫ coord F 1 2 i
  unfold goodLift zeroTarget
  rw [lift_coord, lift_coord, good, dualNumberObj.mk_fstHom]

example : (goodLift ≫ coord (dualNumberObj F) 1 2 0) PUnit.unit = ((0, 2) : F × F) ∧
    (goodLift ≫ coord (dualNumberObj F) 1 2 1) PUnit.unit = (0, 4) := by
  unfold goodLift
  rw [lift_coord, lift_coord]
  exact ⟨rfl, rfl⟩

example : IsPullback (map 1 2 (aug F)) (inc[dualNumberObj F]) (inc[F])
    (Limits.Pi.map fun _ : Fin 2 ↦ dualNumberObj.fstHom F) := by
  apply (isPullback_dualAugmentation_firstOrder_iff_isReduced (ring F) 0).2
  apply (isReduced_iff_pow_one_lt 2 (by decide)).2
  intro x h
  rw [pow_two] at h
  apply ConcreteCategory.hom_ext
  intro t
  have e := ConcreteCategory.congr_hom h t
  change (x t : F) * x t = 0 at e
  change x t = (0 : F)
  exact (by decide : ∀ a : F, a * a = 0 → a = 0) _ e

private abbrev A := TrivSqZeroExt (ZMod 2) (ZMod 2)
private def a : A := TrivSqZeroExt.inr 1
private def bad (i : Fin 2) : P ⟶ dualNumberObj A :=
  ↾fun _ ↦ if i = 0 then (a, 0) else (0, 1)
private def target (i : Fin 2) : P ⟶ A := ↾fun _ ↦ if i = 0 then a else 0

example : (1 : A) + 1 = 0 := rfl

private theorem labels (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide

private theorem targetWords (w : Fin 2 → Fin 2) : (∏ j, target (w j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_two]
  rcases labels (w 0) with h₀ | h₀ <;> rcases labels (w 1) with h₁ | h₁ <;>
    rw [h₀, h₁] <;> rfl

private def targetLift : P ⟶ locus A := lift A 1 2 target targetWords

example : (targetLift ≫ coord A 1 2 0) PUnit.unit = a ∧
    (targetLift ≫ coord A 1 2 1) PUnit.unit = 0 := by
  unfold targetLift
  rw [lift_coord, lift_coord]
  exact ⟨rfl, rfl⟩

example : (Pi.lift bad ≫ Pi.π (fun _ : Fin 2 ↦ dualNumberObj A) 0) PUnit.unit =
    ((a, 0) : A × A) ∧
    (Pi.lift bad ≫ Pi.π (fun _ : Fin 2 ↦ dualNumberObj A) 1) PUnit.unit = (0, 1) := by
  rw [Pi.lift_comp_π, Pi.lift_comp_π]
  exact ⟨rfl, rfl⟩

example : (bad 0 * bad 0) PUnit.unit = ((0, 0) : A × A) ∧
    (bad 1 * bad 1) PUnit.unit = (0, 0) := ⟨rfl, rfl⟩

private def readOuterMixed (p : P ⟶ dualNumberObj A) : ZMod 2 :=
  ((p ≫ dualNumberObj.sndHom A) PUnit.unit).snd

example : readOuterMixed (bad 0 * bad 1) = 1 := rfl

private theorem compatible : targetLift ≫ inc[A] = Pi.lift bad ≫
    Limits.Pi.map (fun _ : Fin 2 ↦ dualNumberObj.fstHom A) := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
  change targetLift ≫ coord A 1 2 i = bad i ≫ dualNumberObj.fstHom A
  rw [targetLift, lift_coord]
  rcases labels i with rfl | rfl <;> rfl

private theorem noLift : ¬ ∃ p : P ⟶ locus (dualNumberObj A),
    p ≫ inc[dualNumberObj A] = Pi.lift bad := by
  rintro ⟨p, hp⟩
  have hcoord (i : Fin 2) : p ≫ coord (dualNumberObj A) 1 2 i = bad i :=
    (Category.assoc p (inc[dualNumberObj A]) (Pi.π _ i)).symm.trans
      ((congrArg (fun q ↦ q ≫ Pi.π _ i) hp).trans (Pi.lift_comp_π bad i))
  have e := prod_coord (dualNumberObj A) 1 2 p (fun i : Fin 2 ↦ i)
  rw [Fin.prod_univ_two, hcoord, hcoord] at e
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg readOuterMixed e)

example : ¬ IsPullback (map 1 2 (aug A)) (inc[dualNumberObj A]) (inc[A])
    (Limits.Pi.map fun _ : Fin 2 ↦ dualNumberObj.fstHom A) := by
  intro h
  exact noLift ⟨h.lift targetLift (Pi.lift bad) compatible, h.lift_snd _ _ _⟩

end HigherTupleDualAugmentationReducedTests
