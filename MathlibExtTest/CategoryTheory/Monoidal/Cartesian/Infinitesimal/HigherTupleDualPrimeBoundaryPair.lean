/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrimeBoundaryPair
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
In characteristic three, the two roots give an actual order-four tuple. The word
`0011` reads the nonzero top monomial in its original coordinates.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Polynomial higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleDualPrimeBoundaryTwoGeneratorsTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev F := ZMod 3
private abbrev B := AdjoinRoot ((X : F[X]) ^ 3)
private abbrev A := AdjoinRoot ((X : B[X]) ^ 3)
private abbrev P := 𝟙_ Type
private abbrev s : B := AdjoinRoot.root ((X : F[X]) ^ 3)
private abbrev x : A := AdjoinRoot.of ((X : B[X]) ^ 3) s
private abbrev y : A := AdjoinRoot.root ((X : B[X]) ^ 3)

private theorem x_cube : x ^ 3 = 0 := by
  rw [← map_pow]
  change AdjoinRoot.of ((X : B[X]) ^ 3) ((AdjoinRoot.mk ((X : F[X]) ^ 3) X) ^ 3) = 0
  rw [← map_pow, AdjoinRoot.mk_self, map_zero]

private theorem y_cube : y ^ 3 = 0 := by
  change (AdjoinRoot.mk ((X : B[X]) ^ 3) X) ^ 3 = 0
  rw [← map_pow, AdjoinRoot.mk_self]

private def val (i : Fin 2) : A := if i = 0 then x else y
private def entry (i : Fin 2) : P ⟶ A := ↾fun _ ↦ val i

private theorem words (w : Fin 5 → Fin 2) : (∏ j, entry (w j)) = 0 := by
  rw [Fin.prod_univ_five]
  apply ConcreteCategory.hom_ext
  intro t
  change val (w 0) * val (w 1) * val (w 2) * val (w 3) * val (w 4) = 0
  let c (i : Fin 2) := (Finset.univ.filter fun j ↦ w j = i).card
  have count : c 0 + c 1 = 5 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := w) (fun _ _ ↦ Finset.mem_univ _)
    simpa only [c, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin] using h.symm
  have product : (∏ i, val i ^ c i) = ∏ j, val (w j) := by
    simpa only [c, Finset.prod_const] using Finset.prod_fiberwise' Finset.univ w val
  rw [← Fin.prod_univ_five (fun j ↦ val (w j)), ← product, Fin.prod_univ_two]
  have v0 : val 0 = x := rfl
  have v1 : val 1 = y := rfl
  rw [v0, v1]
  by_cases hx : 3 ≤ c 0
  · rw [pow_eq_zero_of_le hx x_cube, zero_mul]
  · rw [pow_eq_zero_of_le (show 3 ≤ c 1 by omega) y_cube, mul_zero]

private def tuple : P ⟶ higherInfinitesimalsTuple A 4 2 := lift A 4 2 entry words
private def topWord : Fin 4 → Fin 2 := ![0, 0, 1, 1]

private theorem topRead :
    (∏ j, tuple ≫ coord A 4 2 (topWord j)) PUnit.unit = x ^ 2 * y ^ 2 := by
  simp only [tuple, lift_coord, Fin.prod_univ_four]
  change x * x * y * y = x ^ 2 * y ^ 2
  rw [pow_two, pow_two, mul_assoc (x * x)]

example : (∏ j, tuple ≫ coord A 4 2 (topWord j)) PUnit.unit ≠ 0 := by
  rw [topRead, ← map_pow, ← AdjoinRoot.mk_C]
  change AdjoinRoot.mk ((X : B[X]) ^ 3) (C (s ^ 2)) *
    (AdjoinRoot.mk ((X : B[X]) ^ 3) X) ^ 2 ≠ 0
  rw [← map_pow, ← map_mul, Ne, AdjoinRoot.mk_eq_zero]
  intro h
  have hc := X_pow_dvd_iff.mp h 2 (by decide)
  rw [C_mul_X_pow_eq_monomial, coeff_monomial_same] at hc
  change (AdjoinRoot.mk ((X : F[X]) ^ 3) X) ^ 2 = 0 at hc
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hc
  have hc' := X_pow_dvd_iff.mp hc 2 (by decide)
  rw [coeff_X_pow_self] at hc'
  exact (by decide : (1 : F) ≠ 0) hc'

private def globalA : (P ⟶ A) ≃+* A where
  toFun a := a PUnit.unit
  invFun a := ↾fun _ ↦ a
  left_inv _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

local notation "inc[" B "]" =>
  (polynomialLocus.ι B (Int.castRingHom (P ⟶ B)) (higherInfinitesimalEquations 4 2) :
    higherInfinitesimalsTuple B 4 2 ⟶ ∏ᶜ fun _ : Fin 2 ↦ B)
private abbrev aug : CommRingObjCat.mk (dualNumberObj A) ⟶ CommRingObjCat.mk A :=
  CommRingObjCat.Hom.mk (dualNumberObj.fstHom A)

example : IsPullback (map 4 2 aug) (inc[dualNumberObj A]) (inc[A])
    (Limits.Pi.map fun _ : Fin 2 ↦ dualNumberObj.fstHom A) :=
  (dualAugmentation_prime_boundary_two_generators (CommRingObjCat.mk A) 3 (by decide) globalA).1

end HigherTupleDualPrimeBoundaryTwoGeneratorsTests
