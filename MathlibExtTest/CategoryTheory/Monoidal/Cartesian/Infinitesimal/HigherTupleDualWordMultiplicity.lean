/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualWordMultiplicity
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
At order three and arity two, the scalar tuple `(2,6)` modulo `16` has zero quartic
words. In the dual tuple `((2,1),(6,0))`, the word `0011` has two equal nonzero
contributions `8` that cancel. The word `0001` has coefficient `8` instead.
The independently supplied dual tuple `((2,1),(6,1))` satisfies every quartic word.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualWordMultiplicityTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev P := 𝟙_ Type
private abbrev D := dualNumberObj A
private abbrev locus (R : Type) [CommRingObj R] := higherInfinitesimalsTuple R 3 2
private abbrev aug : CommRingObjCat.mk D ⟶ CommRingObjCat.mk A := ⟨dualNumberObj.fstHom A⟩

local notation "inc[" R "]" =>
  (polynomialLocus.ι R (Int.castRingHom (𝟙_ Type ⟶ R)) (higherInfinitesimalEquations 3 2) :
    locus R ⟶ ∏ᶜ fun _ : Fin 2 ↦ R)
local notation "augPower" => Limits.Pi.map (fun _ : Fin 2 ↦ dualNumberObj.fstHom A)

private def aValues : Fin 2 → A := ![2, 6]
private def scalar (i : Fin 2) : P ⟶ A := ↾fun _ ↦ aValues i
private def goodEps : Fin 2 → A := ![1, 1]
private def badEps : Fin 2 → A := ![1, 0]
private def entries (eps : Fin 2 → A) (i : Fin 2) : P ⟶ D :=
  dualNumberObj.mk (scalar i) (↾fun _ ↦ eps i)

private theorem scalarWords (w : Fin 4 → Fin 2) : (∏ j, scalar (w j)) = 0 := by
  rw [Fin.prod_univ_four]
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  change aValues (w 0) * aValues (w 1) * aValues (w 2) * aValues (w 3) = 0
  exact (by decide : ∀ i j l m, aValues i * aValues j * aValues l * aValues m = 0)
    (w 0) (w 1) (w 2) (w 3)

private def targetPoint : P ⟶ locus A := lift A 3 2 scalar scalarWords

private theorem goodWords (w : Fin 4 → Fin 2) : (∏ j, entries goodEps (w j)) = 0 := by
  rw [Fin.prod_univ_four]
  simp only [entries, dualNumberObj.mk_mul_mk, dualNumberObj.zero_eq_mk]
  apply dualNumberObj.hom_ext
  · simp only [dualNumberObj.mk_fstHom]
    exact (Fin.prod_univ_four (fun j ↦ scalar (w j))).symm.trans (scalarWords w)
  · simp only [dualNumberObj.mk_sndHom]
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    let p := aValues (w 0)
    let q := aValues (w 1)
    let r := aValues (w 2)
    let s := aValues (w 3)
    change p * q * r * goodEps (w 3) +
      (p * q * goodEps (w 2) + (p * goodEps (w 1) + goodEps (w 0) * q) * r) * s = 0
    exact (by decide : ∀ i j l m,
      aValues i * aValues j * aValues l * goodEps m +
        (aValues i * aValues j * goodEps l +
          (aValues i * goodEps j + goodEps i * aValues j) * aValues l) * aValues m = 0)
      (w 0) (w 1) (w 2) (w 3)

private def goodLift : P ⟶ locus D := lift D 3 2 (entries goodEps) goodWords

example : goodLift ≫ inc[D] = Pi.lift (entries goodEps) := by
  apply Pi.hom_ext
  intro i
  exact (Category.assoc goodLift (inc[D]) (Pi.π _ i)).trans
    ((lift_coord D 3 2 (entries goodEps) goodWords i).trans
      (Pi.lift_comp_π (entries goodEps) i).symm)

example : goodLift ≫ map 3 2 aug = targetPoint := by
  apply hom_ext A 3 2
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc, goodLift, targetPoint, lift_coord, lift_coord]
  exact dualNumberObj.mk_fstHom _ _

private def liftedCoord (i : Fin 2) : A × A := (goodLift ≫ coord D 3 2 i) PUnit.unit

example : liftedCoord 0 = (2, 1) ∧ liftedCoord 1 = (6, 1) := by
  unfold liftedCoord goodLift
  rw [lift_coord, lift_coord]
  exact ⟨rfl, rfl⟩

private def evenWord : Fin 4 → Fin 2 := ![0, 0, 1, 1]
private def oddWord : Fin 4 → Fin 2 := ![0, 0, 0, 1]
private def readWord (w : Fin 4 → Fin 2) : A :=
  ((∏ j, entries badEps (w j)) ≫ dualNumberObj.sndHom A) PUnit.unit

example : (scalar 0 * scalar 1 * scalar 1) PUnit.unit = 8 := rfl

example : readWord evenWord = 0 := by
  simp only [readWord, Fin.prod_univ_four, entries, dualNumberObj.mk_mul_mk,
    dualNumberObj.mk_sndHom]
  rfl

private theorem oddRead : readWord oddWord = 8 := by
  simp only [readWord, Fin.prod_univ_four, entries, dualNumberObj.mk_mul_mk,
    dualNumberObj.mk_sndHom]
  rfl

private theorem badCompatible : targetPoint ≫ inc[A] = Pi.lift (entries badEps) ≫ augPower := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
  change targetPoint ≫ coord A 3 2 i = entries badEps i ≫ dualNumberObj.fstHom A
  rw [targetPoint, lift_coord, entries, dualNumberObj.mk_fstHom]

private theorem noBadLift : ¬ ∃ p : P ⟶ locus D, p ≫ inc[D] = Pi.lift (entries badEps) := by
  rintro ⟨p, hp⟩
  have hcoord (i : Fin 2) : p ≫ coord D 3 2 i = entries badEps i := by
    change p ≫ inc[D] ≫ Pi.π _ i = _
    exact (Category.assoc p (inc[D]) (Pi.π _ i)).symm.trans
      ((congrArg (fun q ↦ q ≫ Pi.π _ i) hp).trans (Pi.lift_comp_π (entries badEps) i))
  have he := prod_coord D 3 2 p oddWord
  simp only [hcoord] at he
  have hz := congrArg (fun f : P ⟶ D ↦ (f ≫ dualNumberObj.sndHom A) PUnit.unit) he
  rw [← readWord, oddRead] at hz
  exact (by decide : (8 : A) ≠ 0) hz

example : ¬ IsPullback (map 3 2 aug) (inc[D]) (inc[A]) augPower := by
  intro h
  exact noBadLift ⟨h.lift targetPoint (Pi.lift (entries badEps)) badCompatible, h.lift_snd _ _ _⟩

local notation "occ[" w "," i "]" => Finset.card (Finset.filter (fun j ↦ w j = i) Finset.univ)

example (h : IsPullback (map 3 2 aug) (inc[D]) (inc[A]) augPower) :
    (occ[oddWord,0] : P ⟶ A) * scalar 0 ^ (occ[oddWord,0] - 1) *
      (∏ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, scalar j ^ occ[oddWord,j]) = 0 :=
  (isPullback_dualAugmentation_iff_word_multiplicities (CommRingObjCat.mk A) 3 2
    (by decide) (by decide)).mp h scalar scalarWords oddWord 0

end HigherTupleDualWordMultiplicityTests
