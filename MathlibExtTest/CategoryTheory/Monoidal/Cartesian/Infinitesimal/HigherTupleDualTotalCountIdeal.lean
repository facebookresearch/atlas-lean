/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualTotalCountIdeal
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
At order three and arity two in characteristic two, the total count `5` acts as
one even though an individual count of `2` acts as zero. The native square over
`ZMod 2` is cartesian, whereas the word `0001` detects an obstruction over the
truncated polynomial ring `ZMod 2[X]/(X^4)`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Polynomial higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualTotalCountIdealTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev F := ZMod 2
private abbrev P := 𝟙_ Type
private abbrev A := AdjoinRoot ((X : F[X]) ^ 4)
private abbrev x : A := AdjoinRoot.root ((X : F[X]) ^ 4)

private theorem x4 : x ^ 4 = 0 := by
  change (AdjoinRoot.mk ((X : F[X]) ^ 4) X) ^ 4 = 0
  rw [← map_pow, AdjoinRoot.mk_self]

private theorem x3 : x ^ 3 ≠ 0 := by
  change (AdjoinRoot.mk ((X : F[X]) ^ 4) X) ^ 3 ≠ 0
  rw [← map_pow, Ne, AdjoinRoot.mk_eq_zero]
  intro h
  have hcoeff := (Polynomial.X_pow_dvd_iff.mp h) 3 (by decide)
  rw [Polynomial.coeff_X_pow_self] at hcoeff
  exact (by decide : (1 : F) ≠ 0) hcoeff

variable (B : Type) [CommRing B]

local notation "dual[" B "]" => dualNumberObj B
local notation "aug[" B "]" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom B) :
    CommRingObjCat.mk (dualNumberObj B) ⟶ CommRingObjCat.mk B)
local notation "inc[" B "]" =>
  (polynomialLocus.ι B (Int.castRingHom (𝟙_ Type ⟶ B)) (higherInfinitesimalEquations 3 2) :
    higherInfinitesimalsTuple B 3 2 ⟶ ∏ᶜ fun _ : Fin 2 ↦ B)
local notation "cartesian[" B "]" =>
  IsPullback (map 3 2 (aug[B])) (inc[dual[B]]) (inc[B])
    (Limits.Pi.map fun _ : Fin 2 ↦ dualNumberObj.fstHom B)

private theorem counts (two : (2 : B) = 0) : (2 : P ⟶ B) = 0 ∧ (5 : P ⟶ B) = 1 := by
  have twoStage : (2 : P ⟶ B) = 0 := by
    rw [show (2 : P ⟶ B) = 1 + 1 by norm_num]
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ (one_add_one_eq_two : (1 : B) + 1 = 2).trans two
  refine ⟨twoStage, ?_⟩
  calc
    (5 : P ⟶ B) = 2 + 2 + 1 := by norm_num
    _ = 1 := by simp [twoStage]

private theorem twoA : (2 : A) = 0 := by
  let f : F →+* A := AdjoinRoot.of _
  exact (map_natCast f 2).symm.trans ((congrArg f (by decide : (2 : F) = 0)).trans f.map_zero)

example : (2 : P ⟶ F) = 0 ∧ (5 : P ⟶ F) = 1 := counts F (by decide)
example : (2 : P ⟶ A) = 0 ∧ (5 : P ⟶ A) = 1 := counts A twoA

-- Test the native recognition condition independently, at every Type stage.
example : cartesian[F] := by
  apply (isPullback_map_iff_reflects_words 3 2 (aug[F])).mpr
  intro T z h w
  have constant (i : Fin 2) : z i ≫ dualNumberObj.fstHom F = 0 := by
    apply ConcreteCategory.hom_ext
    intro t
    have hi := ConcreteCategory.congr_hom (h (fun _ ↦ i)) t
    rw [Fin.prod_univ_four] at hi
    let a := (z i ≫ dualNumberObj.fstHom F) t
    change a * a * a * a = 0 at hi
    exact (by decide : ∀ a : F, a * a * a * a = 0 → a = 0) a hi
  have pure (i : Fin 2) : z i = dualNumberObj.mk 0 (z i ≫ dualNumberObj.sndHom F) := by
    rw [← constant i, dualNumberObj.mk_fstHom_sndHom]
  rw [Fin.prod_univ_four, pure (w 0), pure (w 1), dualNumberObj.mk_mul_mk]
  simp only [zero_mul, mul_zero, add_zero, ← dualNumberObj.zero_eq_mk]

private def body (i : Fin 2) : A := if i = 0 then x else 0
private def entry (i : Fin 2) : P ⟶ dual[A] :=
  dualNumberObj.mk (↾fun _ ↦ body i) (if i = 0 then 0 else 1)

private theorem augmentedWords (w : Fin 4 → Fin 2) :
    (∏ j, entry (w j) ≫ (aug[A]).hom) = 0 := by
  simp only [entry, dualNumberObj.mk_fstHom, Fin.prod_univ_four]
  apply ConcreteCategory.hom_ext
  intro t
  change body (w 0) * body (w 1) * body (w 2) * body (w 3) = 0
  by_cases h0 : w 0 = 0 <;> by_cases h1 : w 1 = 0 <;>
    by_cases h2 : w 2 = 0 <;> by_cases h3 : w 3 = 0 <;>
    simp [body, h0, h1, h2, h3]
  simpa only [pow_succ, pow_zero, one_mul] using x4

private def evenWord : Fin 4 → Fin 2 := ![0, 0, 1, 1]

-- In `0011`, label zero has a vanishing count in the actual coefficient ring.
example : (((Finset.univ.filter (fun j ↦ evenWord j = 0)).card : ℕ) : P ⟶ A) = 0 := by
  have count : (Finset.univ.filter (fun j ↦ evenWord j = 0)).card = 2 := by decide
  rw [count]
  exact (counts A twoA).1

private def oddWord : Fin 4 → Fin 2 := ![0, 0, 0, 1]

private theorem mixedRead :
    ((∏ j, entry (oddWord j)) ≫ dualNumberObj.sndHom A) PUnit.unit = x ^ 3 := by
  simp only [Fin.prod_univ_four]
  change (((entry 0 * entry 0 * entry 0 * entry 1) ≫ dualNumberObj.sndHom A) PUnit.unit) = _
  have e0 : entry 0 = dualNumberObj.mk (↾fun _ ↦ x) 0 := rfl
  have e1 : entry 1 = dualNumberObj.mk 0 1 := rfl
  simp only [e0, e1, dualNumberObj.mk_mul_mk, dualNumberObj.mk_sndHom, mul_one,
    mul_zero, zero_mul, add_zero]
  change x * x * x = x ^ 3
  simp only [pow_succ, pow_zero, one_mul]

example : ¬ cartesian[A] := by
  intro square
  have h := (isPullback_map_iff_reflects_words 3 2 (aug[A])).mp square P entry
    augmentedWords oddWord
  have hz := congrArg (fun f : P ⟶ dual[A] ↦ (f ≫ dualNumberObj.sndHom A) PUnit.unit) h
  rw [mixedRead, dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom] at hz
  exact x3 hz

end HigherTupleDualTotalCountIdealTests
