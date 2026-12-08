/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrimeBoundaryPair
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Tactic.LinearCombination

/-!
At the arity-two boundary in characteristic five, use the non-monomial scalars
`x + x²` and `y + y²` with epsilon coordinates `2` and `3`. The shortened word
`00001111` survives, but its extension `000001111` has zero coefficients.
For `000000111`, the shortened product already vanishes.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Polynomial higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualPrimeBoundaryFiveTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev F := ZMod 5
private abbrev P := 𝟙_ Type
private abbrev B := AdjoinRoot ((X : F[X]) ^ 5)
private abbrev A := AdjoinRoot ((X : B[X]) ^ 5)
private abbrev D := dualNumberObj A
private abbrev s : B := AdjoinRoot.root ((X : F[X]) ^ 5)
private abbrev x : A := AdjoinRoot.of ((X : B[X]) ^ 5) s
private abbrev y : A := AdjoinRoot.root ((X : B[X]) ^ 5)

private theorem xFive : x ^ 5 = 0 := by
  rw [← map_pow]
  change AdjoinRoot.of ((X : B[X]) ^ 5) ((AdjoinRoot.mk ((X : F[X]) ^ 5) X) ^ 5) = 0
  rw [← map_pow, AdjoinRoot.mk_self, map_zero]

private theorem yFive : y ^ 5 = 0 := by
  change (AdjoinRoot.mk ((X : B[X]) ^ 5) X) ^ 5 = 0
  rw [← map_pow, AdjoinRoot.mk_self]

private theorem fiveA : (5 : A) = 0 := by
  let f : F →+* A := (AdjoinRoot.of ((X : B[X]) ^ 5)).comp (AdjoinRoot.of ((X : F[X]) ^ 5))
  exact (map_natCast f 5).symm.trans ((congrArg f (by decide : (5 : F) = 0)).trans f.map_zero)

private def const : A →+* (P ⟶ A) where
  toFun a := ↾fun _ ↦ a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem fiveStage : (5 : P ⟶ A) = 0 := by
  exact (map_natCast const 5).symm.trans ((congrArg const fiveA).trans const.map_zero)

private def scalar (i : Fin 2) : A := if i = 0 then x + x ^ 2 else y + y ^ 2
private def epsilon (i : Fin 2) : A := if i = 0 then 2 else 3
private def entry (i : Fin 2) : P ⟶ D := dualNumberObj.mk (const (scalar i)) (const (epsilon i))

private theorem scalarFive (i : Fin 2) : scalar i ^ 5 = 0 := by
  have vanish (t : A) (ht : t ^ 5 = 0) : (t + t ^ 2) ^ 5 = 0 := by
    rw [show t + t ^ 2 = t * (1 + t) by ring, mul_pow, ht, zero_mul]
  by_cases h : i = 0
  · simpa only [scalar, h, ite_true] using vanish x xFive
  · simpa only [scalar, h, ite_false] using vanish y yFive

private theorem entryFive (i : Fin 2) : entry i ^ 5 = 0 := by
  apply (dualNumberObj.homRingEquiv A P).injective
  rw [map_pow, entry, dualNumberObj.homRingEquiv_mk, map_zero]
  apply TrivSqZeroExt.ext
  · change const (scalar i) ^ 5 = 0
    rw [← map_pow, scalarFive, map_zero]
  · let z : DualNumber (P ⟶ A) := (const (scalar i), const (epsilon i))
    change (z ^ (5 : ℕ)).snd = 0
    have hs := TrivSqZeroExt.snd_pow z 5
    rw [hs]
    change (5 : ℕ) • (const (scalar i) ^ 4 * const (epsilon i)) = 0
    rw [nsmul_eq_mul, show ((5 : ℕ) : P ⟶ A) = 5 from rfl, fiveStage, zero_mul]

private def count {m : ℕ} (w : Fin m → Fin 2) (i : Fin 2) : ℕ :=
  (Finset.univ.filter fun j ↦ w j = i).card

private theorem factorWord {S : Type*} [CommMonoid S] {m : ℕ}
    (v : Fin 2 → S) (w : Fin m → Fin 2) :
    (∏ j, v (w j)) = v 0 ^ count w 0 * v 1 ^ count w 1 := by
  have h : (∏ i, v i ^ count w i) = ∏ j, v (w j) := by
    simpa only [count, Finset.prod_const] using Finset.prod_fiberwise' Finset.univ w v
  rw [Fin.prod_univ_two] at h
  exact h.symm

private theorem allWords (w : Fin 9 → Fin 2) : (∏ j, entry (w j)) = 0 := by
  have counts : count w 0 + count w 1 = 9 := by
    have hs := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := w) (fun _ _ ↦ Finset.mem_univ _)
    simpa only [count, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two] using hs.symm
  rw [factorWord]
  by_cases h : 5 ≤ count w 0
  · rw [pow_eq_zero_of_le h (entryFive 0), zero_mul]
  · rw [pow_eq_zero_of_le (show 5 ≤ count w 1 by omega) (entryFive 1), mul_zero]

private def point : P ⟶ higherInfinitesimalsTuple D 8 2 := lift D 8 2 entry allWords
private abbrev aug : CommRingObjCat.mk D ⟶ CommRingObjCat.mk A :=
  CommRingObjCat.Hom.mk (dualNumberObj.fstHom A)
private def image : P ⟶ higherInfinitesimalsTuple A 8 2 := point ≫ map 8 2 aug
private def before (i : Fin 2) : P ⟶ D := point ≫ coord D 8 2 i
private def after (i : Fin 2) : P ⟶ A := image ≫ coord A 8 2 i

private theorem before_eq (i : Fin 2) : before i = entry i := lift_coord D 8 2 entry allWords i

private theorem after_eq (i : Fin 2) : after i = const (scalar i) := by
  unfold after image
  rw [Category.assoc, map_coord]
  change before i ≫ dualNumberObj.fstHom A = _
  rw [before_eq, entry, dualNumberObj.mk_fstHom]

example : (before 0 ≫ dualNumberObj.fstHom A) PUnit.unit = x + x ^ 2 ∧
    (before 1 ≫ dualNumberObj.fstHom A) PUnit.unit = y + y ^ 2 ∧
    (before 0 ≫ dualNumberObj.sndHom A) PUnit.unit = (2 : A) ∧
    (before 1 ≫ dualNumberObj.sndHom A) PUnit.unit = (3 : A) := by
  simp only [before_eq, entry, dualNumberObj.mk_fstHom, dualNumberObj.mk_sndHom]
  exact ⟨rfl, rfl, rfl, rfl⟩

example : after 0 PUnit.unit = x + x ^ 2 ∧ after 1 PUnit.unit = y + y ^ 2 := by
  rw [after_eq, after_eq]
  exact ⟨rfl, rfl⟩

private def balanced : Fin 9 → Fin 2 := ![0, 0, 0, 0, 0, 1, 1, 1, 1]
private def overflow : Fin 9 → Fin 2 := ![0, 0, 0, 0, 0, 0, 1, 1, 1]

example : count balanced 0 = 5 ∧ count overflow 0 = 6 := by decide

private theorem fourth (t : A) (ht : t ^ 5 = 0) : (t + t ^ 2) ^ 4 = t ^ 4 := by
  linear_combination (4 + 6 * t + 4 * t ^ 2 + t ^ 3) * ht

private theorem topNonzero : x ^ 4 * y ^ 4 ≠ 0 := by
  rw [← map_pow, ← AdjoinRoot.mk_C]
  change AdjoinRoot.mk ((X : B[X]) ^ 5) (C (s ^ 4)) *
    (AdjoinRoot.mk ((X : B[X]) ^ 5) X) ^ 4 ≠ 0
  rw [← map_pow, ← map_mul, Ne, AdjoinRoot.mk_eq_zero]
  intro h
  have hc := X_pow_dvd_iff.mp h 4 (by decide)
  rw [C_mul_X_pow_eq_monomial, coeff_monomial_same] at hc
  change (AdjoinRoot.mk ((X : F[X]) ^ 5) X) ^ 4 = 0 at hc
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hc
  have hc' := X_pow_dvd_iff.mp hc 4 (by decide)
  rw [coeff_X_pow_self] at hc'
  exact (by decide : (1 : F) ≠ 0) hc'

private theorem balancedTail :
    (∏ j : Fin 8, after (balanced j.succ)) PUnit.unit = x ^ 4 * y ^ 4 := by
  rw [factorWord]
  rw [show count (fun j : Fin 8 ↦ balanced j.succ) 0 = 4 by decide,
    show count (fun j : Fin 8 ↦ balanced j.succ) 1 = 4 by decide, after_eq, after_eq]
  rw [← map_pow, ← map_pow const (scalar 1), ← map_mul]
  change (x + x ^ 2) ^ 4 * (y + y ^ 2) ^ 4 = _
  rw [fourth x xFive, fourth y yFive]

example : (∏ j : Fin 8, after (balanced j.succ)) PUnit.unit * (2 : A) ≠ 0 := by
  rw [balancedTail]
  have unit : IsUnit (2 : A) := IsUnit.of_mul_eq_one 3 (by
    rw [show (2 : A) * 3 = 5 + 1 by norm_num, fiveA, zero_add])
  intro h
  apply topNonzero
  exact unit.mul_right_cancel (h.trans (zero_mul _).symm)

example : (∏ j : Fin 8, after (overflow j.succ)) PUnit.unit = 0 := by
  rw [factorWord, show count (fun j : Fin 8 ↦ overflow j.succ) 0 = 5 by decide, after_eq]
  rw [← map_pow, scalarFive, map_zero, zero_mul]
  rfl

private theorem wordRead (w : Fin 9 → Fin 2) :
    ((∏ j, before (w j)) ≫ dualNumberObj.sndHom A) PUnit.unit = 0 ∧
      ((∏ j, before (w j)) ≫ dualNumberObj.fstHom A) PUnit.unit = 0 ∧
      (∏ j, after (w j)) PUnit.unit = 0 := by
  have h : (∏ j, before (w j)) = 0 := by simpa only [before_eq] using allWords w
  rw [h, dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom, dualNumberObj.mk_fstHom]
  have hs : (∏ j, after (w j)) = 0 := by
    let f : (P ⟶ D) →+* (P ⟶ A) :=
      ((yonedaCommRing.map aug).app (Opposite.op P)).hom
    have leg (i : Fin 2) : after i = f (before i) := by
      rw [after_eq, before_eq, entry]
      change const (scalar i) = dualNumberObj.mk _ _ ≫ dualNumberObj.fstHom A
      rw [dualNumberObj.mk_fstHom]
    simp only [leg, ← map_prod, h, map_zero]
  rw [hs]
  exact ⟨rfl, rfl, rfl⟩

example : ((∏ j, before (balanced j)) ≫ dualNumberObj.sndHom A) PUnit.unit = 0 :=
  (wordRead balanced).1

example : ((∏ j, before (overflow j)) ≫ dualNumberObj.sndHom A) PUnit.unit = 0 :=
  (wordRead overflow).1

private def globalA : (P ⟶ A) ≃+* A where
  toFun a := a PUnit.unit
  invFun := const
  left_inv _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

local notation "inc[" R "]" =>
  (polynomialLocus.ι R (Int.castRingHom (P ⟶ R)) (higherInfinitesimalEquations 8 2) :
    higherInfinitesimalsTuple R 8 2 ⟶ ∏ᶜ fun _ : Fin 2 ↦ R)

example : IsPullback (map 8 2 aug) inc[D] inc[A]
    (Limits.Pi.map fun _ : Fin 2 ↦ dualNumberObj.fstHom A) :=
  (dualAugmentation_prime_boundary_two_generators (CommRingObjCat.mk A) 5 (by decide) globalA).1

end HigherTupleDualPrimeBoundaryFiveTests
