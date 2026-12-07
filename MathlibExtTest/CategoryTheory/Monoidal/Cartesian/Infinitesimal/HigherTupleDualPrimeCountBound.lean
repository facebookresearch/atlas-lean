/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrimeCountBound
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
At order five and arity four in characteristic three, the total count is zero.
The native square is cartesian over `ZMod 3`, but the word `000001` detects
an obstruction over `ZMod 3[X]/(X^6)`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Polynomial higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualPrimeCountBoundTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev F := ZMod 3
private abbrev P := 𝟙_ Type
private abbrev A := AdjoinRoot ((X : F[X]) ^ 6)
private abbrev root : A := AdjoinRoot.root ((X : F[X]) ^ 6)

private theorem rootSix : root ^ 6 = 0 := by
  change (AdjoinRoot.mk ((X : F[X]) ^ 6) X) ^ 6 = 0
  rw [← map_pow, AdjoinRoot.mk_self]

private theorem rootFive : root ^ 5 ≠ 0 := by
  change (AdjoinRoot.mk ((X : F[X]) ^ 6) X) ^ 5 ≠ 0
  rw [← map_pow, Ne, AdjoinRoot.mk_eq_zero]
  intro h
  have hc := (Polynomial.X_pow_dvd_iff.mp h) 5 (by decide)
  rw [Polynomial.coeff_X_pow_self] at hc
  exact (by decide : (1 : F) ≠ 0) hc

local notation "dual[" B "]" => dualNumberObj B
local notation "aug[" B "]" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom B) :
    CommRingObjCat.mk (dualNumberObj B) ⟶ CommRingObjCat.mk B)
local notation "inc[" B "]" =>
  (polynomialLocus.ι B (Int.castRingHom (𝟙_ Type ⟶ B)) (higherInfinitesimalEquations 5 4) :
    higherInfinitesimalsTuple B 5 4 ⟶ ∏ᶜ fun _ : Fin 4 ↦ B)
local notation "cartesian[" B "]" =>
  IsPullback (map 5 4 (aug[B])) (inc[dual[B]]) (inc[B])
    (Limits.Pi.map fun _ : Fin 4 ↦ dualNumberObj.fstHom B)

private theorem threeA : (3 : A) = 0 := by
  let f : F →+* A := AdjoinRoot.of _
  exact (map_natCast f 3).symm.trans ((congrArg f (by decide : (3 : F) = 0)).trans f.map_zero)

private theorem countThree {B : Type} [CommRing B] (h : (3 : B) = 0) : (3 : P ⟶ B) = 0 := by
  rw [show (3 : P ⟶ B) = 1 + 1 + 1 by norm_num]
  apply ConcreteCategory.hom_ext
  intro t
  change (1 : B) + 1 + 1 = 0
  calc
    (1 : B) + 1 + 1 = 3 := by norm_num
    _ = 0 := h

private theorem counts {B : Type} [CommRing B] (h : (3 : B) = 0) : (9 : P ⟶ B) = 0 := by
  rw [show (9 : P ⟶ B) = 3 * 3 by norm_num, countThree h, zero_mul]

example : (9 : P ⟶ F) = 0 ∧ (9 : P ⟶ A) = 0 := ⟨counts (by decide), counts threeA⟩

private def twice : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]

-- Prepending label zero gives count three, while prepending label one gives count two.
example :
    ((((Finset.univ.filter (fun j ↦ twice j = 0)).card + 1 : ℕ) : P ⟶ F)) = 0 ∧
    IsUnit ((((Finset.univ.filter (fun j ↦ twice j = 1)).card + 1 : ℕ) : P ⟶ F)) := by
  have h0 : (Finset.univ.filter (fun j ↦ twice j = 0)).card = 2 := by decide
  have h1 : (Finset.univ.filter (fun j ↦ twice j = 1)).card = 1 := by decide
  rw [h0, h1]
  refine ⟨countThree (by decide), ?_⟩
  apply IsUnit.of_mul_eq_one (2 : P ⟶ F)
  rw [show ((1 + 1 : ℕ) : P ⟶ F) * 2 = 3 + 1 by norm_num, countThree (by decide), zero_add]

-- The native all-stage criterion, independently of the prime count bound.
example : cartesian[F] := by
  apply (isPullback_map_iff_reflects_words 5 4 (aug[F])).mpr
  intro T z h w
  have constant (i : Fin 4) : z i ≫ dualNumberObj.fstHom F = 0 := by
    apply ConcreteCategory.hom_ext
    intro t
    have hi := ConcreteCategory.congr_hom (h (fun _ ↦ i)) t
    rw [Fin.prod_univ_six] at hi
    let a := (z i ≫ dualNumberObj.fstHom F) t
    change a * a * a * a * a * a = 0 at hi
    exact (by decide : ∀ a : F, a * a * a * a * a * a = 0 → a = 0) a hi
  have pure (i : Fin 4) : z i = dualNumberObj.mk 0 (z i ≫ dualNumberObj.sndHom F) := by
    rw [← constant i, dualNumberObj.mk_fstHom_sndHom]
  rw [Fin.prod_univ_six, pure (w 0), pure (w 1), dualNumberObj.mk_mul_mk]
  simp only [zero_mul, mul_zero, add_zero, ← dualNumberObj.zero_eq_mk]

private def body (i : Fin 4) : A := if i = 0 then root else 0
private def entry (i : Fin 4) : P ⟶ dual[A] :=
  dualNumberObj.mk (↾fun _ ↦ body i) (if i = 0 then 0 else 1)

private theorem allAugmentedWords (w : Fin 6 → Fin 4) : (∏ j, entry (w j) ≫ (aug[A]).hom) = 0 := by
  simp only [entry, dualNumberObj.mk_fstHom, Fin.prod_univ_six]
  apply ConcreteCategory.hom_ext
  intro t
  change body (w 0) * body (w 1) * body (w 2) * body (w 3) * body (w 4) * body (w 5) = 0
  by_cases h0 : w 0 = 0 <;> by_cases h1 : w 1 = 0 <;> by_cases h2 : w 2 = 0 <;>
    by_cases h3 : w 3 = 0 <;> by_cases h4 : w 4 = 0 <;> by_cases h5 : w 5 = 0 <;>
    simp [body, h0, h1, h2, h3, h4, h5]
  simpa only [pow_succ, pow_zero, one_mul] using rootSix

private def oneOff : Fin 6 → Fin 4 := ![0, 0, 0, 0, 0, 1]

private theorem mixedRead :
    ((∏ j, entry (oneOff j)) ≫ dualNumberObj.sndHom A) PUnit.unit = root ^ 5 := by
  rw [Fin.prod_univ_six]
  change ((entry 0 * entry 0 * entry 0 * entry 0 * entry 0 * entry 1) ≫
    dualNumberObj.sndHom A) PUnit.unit = _
  have e0 : entry 0 = dualNumberObj.mk (↾fun _ ↦ root) 0 := rfl
  have e1 : entry 1 = dualNumberObj.mk 0 1 := rfl
  simp only [e0, e1, dualNumberObj.mk_mul_mk, dualNumberObj.mk_sndHom,
    mul_one, mul_zero, zero_mul, add_zero]
  change root * root * root * root * root = root ^ 5
  simp only [pow_succ, pow_zero, one_mul]

example : ¬ cartesian[A] := by
  intro square
  have h := (isPullback_map_iff_reflects_words 5 4 (aug[A])).mp square P entry
    allAugmentedWords oneOff
  have hz := congrArg (fun f : P ⟶ dual[A] ↦ (f ≫ dualNumberObj.sndHom A) PUnit.unit) h
  rw [mixedRead, dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom] at hz
  exact rootFive hz

end HigherTupleDualPrimeCountBoundTests
