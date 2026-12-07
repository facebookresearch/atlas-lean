/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualAugmentationIdeal
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-! Over `ZMod 4`, the nonzero cubic-nilpotent scalar is square-zero, so the order-two
augmentation square is a pullback. Over `ZMod 27`, repeating the scalar `3` twice
and then using a pure epsilon entry gives the nonzero coefficient `9`. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CommRingObj RingObj

namespace HigherTupleDualAugmentationIdealTests

open higherInfinitesimalsTuple

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev P := 𝟙_ Type
private abbrev ring (A : Type) [CommRing A] := CommRingObjCat.mk A
private abbrev dual (A : Type) [CommRing A] := CommRingObjCat.mk (dualNumberObj A)
private abbrev locus (A : Type) [CommRingObj A] := higherInfinitesimalsTuple A 2 3

local notation "inc[" A "]" =>
  (polynomialLocus.ι A (Int.castRingHom (𝟙_ Type ⟶ A)) (higherInfinitesimalEquations 2 3) :
    locus A ⟶ ∏ᶜ fun _ : Fin 3 ↦ A)

private def aug (A : Type) [CommRing A] : dual A ⟶ ring A := ⟨dualNumberObj.fstHom A⟩

private theorem labels (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

private theorem reflectsModFour (X : Type) (x : Fin 3 → (X ⟶ dualNumberObj (ZMod 4)))
    (h : ∀ w : Fin 3 → Fin 3, (∏ j, x (w j) ≫ (aug (ZMod 4)).hom) = 0)
    (w : Fin 3 → Fin 3) : (∏ j, x (w j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  have body (i : Fin 3) : (x i t).1 = (0 : ZMod 4) ∨ (x i t).1 = 2 := by
    have e := h (fun _ ↦ i)
    rw [Fin.prod_univ_three] at e
    have he := ConcreteCategory.congr_hom e t
    change (x i t).1 * (x i t).1 * (x i t).1 = (0 : ZMod 4) at he
    exact (by decide : ∀ a : ZMod 4, a * a * a = 0 → a = 0 ∨ a = 2) _ he
  have annihilate (i j : Fin 3) : (x i t).1 * (x j t).1 = (0 : ZMod 4) := by
    rcases body i with hi | hi <;> rcases body j with hj | hj <;> rw [hi, hj] <;> decide
  rw [Fin.prod_univ_three]
  let a := x (w 0) t
  let b := x (w 1) t
  let c := x (w 2) t
  change ((a.1 * b.1 * c.1, a.1 * b.1 * c.2 + (a.1 * b.2 + a.2 * b.1) * c.1) :
    ZMod 4 × ZMod 4) = (0, 0)
  have ab : a.1 * b.1 = 0 := annihilate (w 0) (w 1)
  have ac : a.1 * c.1 = 0 := annihilate (w 0) (w 2)
  have bc : b.1 * c.1 = 0 := annihilate (w 1) (w 2)
  apply Prod.ext
  · change a.1 * b.1 * c.1 = 0
    rw [ab, zero_mul]
  · change a.1 * b.1 * c.2 + (a.1 * b.2 + a.2 * b.1) * c.1 = 0
    rw [ab, zero_mul, zero_add, add_mul, mul_right_comm a.1, ac, zero_mul,
      mul_assoc a.2, bc, mul_zero, add_zero]

private theorem squareModFour : IsPullback (map 2 3 (aug (ZMod 4)))
    (inc[dualNumberObj (ZMod 4)]) (inc[(ZMod 4 : Type)])
    (Limits.Pi.map fun _ : Fin 3 ↦ dualNumberObj.fstHom (ZMod 4)) :=
  (isPullback_map_iff_reflects_words 2 3 (aug (ZMod 4))).2 reflectsModFour

example (a : Fin 2 → (P ⟶ ZMod 4)) : Ideal.span (Set.range a) ^ 3 = ⊥ →
    Ideal.span (Set.range a) ^ 2 = ⊥ :=
  (isPullback_dualAugmentation_iff_ideal_powers (ring (ZMod 4)) 2 0 (by decide)).1 squareModFour a

private def good (i : Fin 3) : P ⟶ dualNumberObj (ZMod 4) :=
  ↾fun _ ↦ if i = 0 then (2, 1) else if i = 1 then (2, 2) else (0, 3)

private theorem goodWords (w : Fin 3 → Fin 3) : (∏ j, good (w j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_three]
  rcases labels (w 0) with e₀ | e₀ | e₀ <;> rcases labels (w 1) with e₁ | e₁ | e₁ <;>
    rcases labels (w 2) with e₂ | e₂ | e₂ <;> rw [e₀, e₁, e₂] <;> rfl

private def goodLift : P ⟶ locus (dualNumberObj (ZMod 4)) := lift _ 2 3 good goodWords

private def goodTarget : P ⟶ locus (ZMod 4) :=
  lift _ 2 3 (fun i ↦ good i ≫ dualNumberObj.fstHom (ZMod 4)) fun w ↦ by
    let f : (P ⟶ dualNumberObj (ZMod 4)) →+* (P ⟶ ZMod 4) :=
      ((yonedaCommRing.map (aug (ZMod 4))).app (op P)).hom
    change (∏ i, f (good (w i))) = 0
    rw [← map_prod, goodWords, map_zero]

example : goodLift ≫ inc[dualNumberObj (ZMod 4)] = Pi.lift good := by
  apply Pi.hom_ext
  intro i
  exact (Category.assoc goodLift (inc[dualNumberObj (ZMod 4)]) (Pi.π _ i)).trans
    ((lift_coord _ 2 3 good goodWords i).trans (Pi.lift_comp_π good i).symm)

example : goodLift ≫ map 2 3 (aug (ZMod 4)) = goodTarget := by
  apply hom_ext (ZMod 4) 2 3
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc]
  unfold goodLift goodTarget
  rw [lift_coord, lift_coord]
  rfl

example : (goodLift ≫ coord (dualNumberObj (ZMod 4)) 2 3 0) PUnit.unit =
      ((2, 1) : ZMod 4 × ZMod 4) ∧
    (goodLift ≫ coord (dualNumberObj (ZMod 4)) 2 3 1) PUnit.unit = (2, 2) ∧
    (goodLift ≫ coord (dualNumberObj (ZMod 4)) 2 3 2) PUnit.unit = (0, 3) := by
  unfold goodLift
  rw [lift_coord, lift_coord, lift_coord]
  exact ⟨rfl, rfl, rfl⟩

example : ((good 0 * good 1) ≫ dualNumberObj.sndHom (ZMod 4)) PUnit.unit = 2 := rfl

example : (goodTarget ≫ coord (ZMod 4) 2 3 0) PUnit.unit = (2 : ZMod 4) ∧
    (goodTarget ≫ coord (ZMod 4) 2 3 1) PUnit.unit = 2 ∧
    (goodTarget ≫ coord (ZMod 4) 2 3 2) PUnit.unit = 0 := by
  unfold goodTarget
  rw [lift_coord, lift_coord, lift_coord]
  exact ⟨rfl, rfl, rfl⟩

private abbrev A := ZMod 27

private def three : P ⟶ A := ↾fun _ ↦ 3

example : Ideal.span ({three} : Set (P ⟶ A)) ^ 3 = ⊥ ∧
    Ideal.span ({three} : Set (P ⟶ A)) ^ 2 ≠ ⊥ := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
  refine ⟨?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro t
    change (3 : A) ^ 3 = 0
    decide
  · intro e
    exact (by decide : (9 : A) ≠ 0)
      (ConcreteCategory.congr_hom (Ideal.span_singleton_eq_bot.mp e) PUnit.unit)
private def bad (i : Fin 3) : P ⟶ dualNumberObj A := ↾fun _ ↦ if i = 0 then (3, 0) else (0, 1)
private def target (i : Fin 3) : P ⟶ A := ↾fun _ ↦ if i = 0 then 3 else 0

private theorem targetWords (w : Fin 3 → Fin 3) : (∏ j, target (w j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_three]
  change (if w 0 = 0 then (3 : A) else 0) * (if w 1 = 0 then 3 else 0) *
    (if w 2 = 0 then 3 else 0) = 0
  by_cases e₀ : w 0 = 0 <;> by_cases e₁ : w 1 = 0 <;> by_cases e₂ : w 2 = 0 <;>
    simp only [e₀, e₁, e₂, ite_true, ite_false, zero_mul, mul_zero]
  rfl

private def targetLift : P ⟶ locus A := lift A 2 3 target targetWords

example : (targetLift ≫ coord A 2 3 0) PUnit.unit = 3 ∧
    (targetLift ≫ coord A 2 3 1) PUnit.unit = 0 := by
  unfold targetLift
  rw [lift_coord, lift_coord]
  exact ⟨rfl, rfl⟩

private theorem compatible : targetLift ≫ inc[A] = Pi.lift bad ≫
    Limits.Pi.map (fun _ : Fin 3 ↦ dualNumberObj.fstHom A) := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
  change targetLift ≫ coord A 2 3 i = bad i ≫ dualNumberObj.fstHom A
  rw [targetLift, lift_coord]
  rcases labels i with rfl | rfl | rfl <;> rfl

private def mixedWord (i : Fin 3) : Fin 3 := if i = 2 then 1 else 0
private def readEps (p : P ⟶ dualNumberObj A) : A := (p ≫ dualNumberObj.sndHom A) PUnit.unit

example : readEps (bad 0 * bad 0 * bad 1) = 9 := rfl

private theorem noLift : ¬ ∃ p : P ⟶ locus (dualNumberObj A),
    p ≫ inc[dualNumberObj A] = Pi.lift bad := by
  rintro ⟨p, hp⟩
  have hcoord (i : Fin 3) : p ≫ coord (dualNumberObj A) 2 3 i = bad i :=
    (Category.assoc p (inc[dualNumberObj A]) (Pi.π _ i)).symm.trans
      ((congrArg (fun q ↦ q ≫ Pi.π _ i) hp).trans (Pi.lift_comp_π bad i))
  have e := prod_coord (dualNumberObj A) 2 3 p mixedWord
  simp only [hcoord] at e
  exact (by decide : (9 : A) ≠ 0) (congrArg readEps e)

example : ¬ IsPullback (map 2 3 (aug A)) (inc[dualNumberObj A]) (inc[A])
    (Limits.Pi.map fun _ : Fin 3 ↦ dualNumberObj.fstHom A) := by
  intro h
  exact noLift ⟨h.lift targetLift (Pi.lift bad) compatible, h.lift_snd _ _ _⟩

end HigherTupleDualAugmentationIdealTests
