/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrimeCountBoundary
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
The two epsilon generators in the iterated dual numbers have nonzero mixed product.
The native scalar tuple with these coordinates has all its cubic words zero.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualPrimeCountBoundaryTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev F := ZMod 2
private abbrev P := 𝟙_ Type
private abbrev B := dualNumberObj F
private abbrev A := dualNumberObj B

private def globalF : (P ⟶ F) ≃+* F where
  toFun f := f PUnit.unit
  invFun x := ↾fun _ ↦ x
  left_inv _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def epsilon : P ⟶ B := dualNumberObj.mk 0 1
private def x : P ⟶ A := dualNumberObj.mk epsilon 0
private def y : P ⟶ A := dualNumberObj.mk 0 1

private theorem xSquare : x * x = 0 := by
  simp only [x, epsilon, dualNumberObj.mk_mul_mk, zero_mul, mul_zero, add_zero,
    ← dualNumberObj.zero_eq_mk]

private theorem ySquare : y * y = 0 := by
  simp only [y, dualNumberObj.mk_mul_mk, zero_mul, mul_zero, add_zero,
    ← dualNumberObj.zero_eq_mk]

private theorem xy : x * y = dualNumberObj.mk 0 epsilon := by
  simp only [x, y, dualNumberObj.mk_mul_mk, mul_zero, mul_one, add_zero]

private def entry (i : Fin 2) : P ⟶ A := if i = 0 then x else y

private theorem words (w : Fin 3 → Fin 2) : (∏ j, entry (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  by_cases h0 : w 0 = 0 <;> by_cases h1 : w 1 = 0 <;> by_cases h2 : w 2 = 0 <;>
    simp only [entry, h0, h1, h2, ite_true, ite_false]
  all_goals first
    | rw [xSquare, zero_mul]
    | rw [ySquare, zero_mul]
    | rw [mul_assoc, xSquare, mul_zero]
    | rw [mul_assoc, ySquare, mul_zero]
    | rw [mul_right_comm, xSquare, zero_mul]
    | rw [mul_right_comm, ySquare, zero_mul]

private def tuple : P ⟶ higherInfinitesimalsTuple A 2 2 := lift A 2 2 entry words

example : ((((tuple ≫ coord A 2 2 0) * (tuple ≫ coord A 2 2 1)) ≫
    dualNumberObj.sndHom B) ≫ dualNumberObj.sndHom F) PUnit.unit = (1 : F) := by
  unfold tuple
  rw [lift_coord, lift_coord]
  change (((x * y) ≫ dualNumberObj.sndHom B) ≫ dualNumberObj.sndHom F) PUnit.unit = _
  rw [xy, dualNumberObj.mk_sndHom, epsilon, dualNumberObj.mk_sndHom]
  rfl

private abbrev I : Ideal (P ⟶ A) := Ideal.span {x, y}

example : I ^ 2 ≠ ⊥ := by
  intro h
  have hm : x * y ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  rw [h, Ideal.mem_bot, xy] at hm
  have hs := congrArg (fun f : P ⟶ A ↦
    ((f ≫ dualNumberObj.sndHom B) ≫ dualNumberObj.sndHom F) PUnit.unit) hm
  rw [dualNumberObj.mk_sndHom, epsilon, dualNumberObj.mk_sndHom,
    dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom,
    dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom] at hs
  exact (by decide : (1 : F) ≠ 0) hs

local notation "inc[" C "]" =>
  (polynomialLocus.ι C (Int.castRingHom (P ⟶ C)) (higherInfinitesimalEquations 2 2) :
    higherInfinitesimalsTuple C 2 2 ⟶ ∏ᶜ fun _ : Fin 2 ↦ C)
private abbrev aug : CommRingObjCat.mk (dualNumberObj A) ⟶ CommRingObjCat.mk A :=
  CommRingObjCat.Hom.mk (dualNumberObj.fstHom A)

example : IsPullback (map 2 2 aug) (inc[dualNumberObj A]) (inc[A])
    (Limits.Pi.map fun _ : Fin 2 ↦ dualNumberObj.fstHom A) :=
  (dualAugmentation_prime_count_equality_boundary (CommRingObjCat.mk F) globalF).2.1

end HigherTupleDualPrimeCountBoundaryTests
