/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualWordMultiplicity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Fin

/-!
# The equality boundary of the prime count bound

The iterated dual numbers over the two-element ring have square-zero nilpotent
scalars but a two-generated ideal with nonzero square and zero cube.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "P" => 𝟙_ Type
local notation "D[" A "]" => dualNumberObj A
local notation "aug[" A "]" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom A) :
    CommRingObjCat.mk D[A] ⟶ CommRingObjCat.mk A)
local notation "inc[" A "]" =>
  (polynomialLocus.ι A (Int.castRingHom (P ⟶ A)) (higherInfinitesimalEquations 2 2) :
    higherInfinitesimalsTuple A 2 2 ⟶ ∏ᶜ fun _ : Fin 2 ↦ A)

private theorem two_dual (B : Type) [CommRingObj B] (h : (2 : P ⟶ B) = 0) :
    (2 : P ⟶ D[B]) = 0 := by
  rw [← one_add_one_eq_two, dualNumberObj.one_eq_mk, dualNumberObj.mk_add_mk,
    one_add_one_eq_two, h, add_zero, ← dualNumberObj.zero_eq_mk]

private theorem square_zero_of_cube_dual (B : Type) [CommRingObj B]
    (two : (2 : P ⟶ B) = 0) (base : ∀ z : P ⟶ B, z ^ 3 = 0 → z ^ 2 = 0)
    (z : P ⟶ D[B]) (cube : z ^ 3 = 0) : z ^ 2 = 0 := by
  let r : (P ⟶ D[B]) →+* (P ⟶ B) := ((yonedaCommRing.map aug[B]).app (op P)).hom
  let a := r z
  let b := z ≫ dualNumberObj.sndHom B
  have acube : a ^ 3 = 0 := by rw [show a = r z from rfl, ← map_pow, cube, map_zero]
  have asq := base a acube
  have hz : dualNumberObj.mk a b = z := dualNumberObj.mk_fstHom_sndHom z
  have ab : a * b + b * a = 0 := by
    rw [mul_comm b a, ← two_mul, two, zero_mul]
  calc
    z ^ 2 = dualNumberObj.mk a b * dualNumberObj.mk a b := by rw [hz, pow_two]
    _ = 0 := by rw [dualNumberObj.mk_mul_mk, ← pow_two, asq, ab, ← dualNumberObj.zero_eq_mk]

private theorem cube_coefficient {S : Type*} [CommRing S] (two : (2 : S) = 0)
    (a b : S) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) (m n : ℕ) (total : m + n = 3) :
    (m : S) * a ^ (m - 1) * b ^ n = 0 := by
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl | rfl
  · simp
  · have hn : n = 2 := by omega
    subst n
    simp [hb]
  · simp [two]
  · simp [ha]

local notation "occ[" w "," i "]" => Finset.card (Finset.filter (fun j ↦ w j = i) Finset.univ)

private theorem span_pair_powers {S : Type*} [CommRing S] (a b : S)
    (ha : a * a = 0) (hb : b * b = 0) (hab : a * b ≠ 0) :
    (Ideal.span {a, b}) ^ 3 = ⊥ ∧ (Ideal.span {a, b}) ^ 2 ≠ ⊥ := by
  have square : (Ideal.span {a, b}) ^ 2 = Ideal.span {0, a * b} := by
    rw [pow_two, Ideal.span_pair_mul_span_pair, ha, hb, mul_comm b a]
    congr 1
    ext z
    simp [or_comm]
  constructor
  · rw [pow_succ, square, Ideal.span_mul_span, eq_bot_iff, Ideal.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    change u * v ∈ (⊥ : Ideal S)
    rw [Ideal.mem_bot]
    have left : (a * b) * a = 0 := by rw [mul_right_comm, ha, zero_mul]
    have right : (a * b) * b = 0 := by rw [mul_assoc, hb, mul_zero]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [left, right]
  · rw [square]
    intro zero
    apply hab
    have h : a * b ∈ (Ideal.span {0, a * b} : Ideal S) := Ideal.subset_span (by simp)
    rwa [zero, Ideal.mem_bot] at h

/-- For the native iterated dual numbers over a `Type` ring object with global ring
`ZMod 2`, the global scalar `2` is zero and the order-two, arity-two augmentation
square is a pullback. Nevertheless its global ring has a two-generated ideal with
zero cube and nonzero square. This is the equality boundary `k = n * (p - 1)` of the
prime count bound. -/
theorem dualAugmentation_prime_count_equality_boundary
    (F : CommRingObjCat Type) (hF : (P ⟶ F.X) ≃+* ZMod 2) :
    let A := D[D[F.X]]
    (2 : P ⟶ A) = 0 ∧ IsPullback (map 2 2 aug[A]) (inc[D[A]]) (inc[A])
      (Limits.Pi.map fun _ : Fin 2 ↦ dualNumberObj.fstHom A) ∧
      ∃ x y : P ⟶ A, (Ideal.span {x, y}) ^ 3 = ⊥ ∧ (Ideal.span {x, y}) ^ 2 ≠ ⊥ := by
  let A := D[D[F.X]]
  have twoF : (2 : P ⟶ F.X) = 0 := by
    apply hF.injective
    simpa only [map_ofNat, map_zero] using (show (2 : ZMod 2) = 0 by decide)
  have base : ∀ z : P ⟶ F.X, z ^ 3 = 0 → z ^ 2 = 0 := by
    intro z hz
    apply hF.injective
    rw [map_pow, map_zero]
    have hc : (hF z) ^ 3 = 0 := by rw [← map_pow, hz, map_zero]
    exact (by decide : ∀ a : ZMod 2, a ^ 3 = 0 → a ^ 2 = 0) _ hc
  have twoA := two_dual D[F.X] (two_dual F.X twoF)
  have cubeA := square_zero_of_cube_dual D[F.X] (two_dual F.X twoF)
    (square_zero_of_cube_dual F.X twoF base)
  refine ⟨twoA, ?_, ?_⟩
  · apply (isPullback_dualAugmentation_iff_word_multiplicities (CommRingObjCat.mk A) 2 2
      (by decide) (by decide)).mpr
    intro a ha w i
    have sq (j : Fin 2) : a j ^ 2 = 0 := cubeA (a j) (by simpa using ha (fun _ ↦ j))
    have total : occ[w,0] + occ[w,1] = 3 := by
      have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := w) (fun _ _ ↦ Finset.mem_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two] using h.symm
    have er0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have er1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hlabel : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hlabel with rfl | rfl
    · simpa only [er0, Finset.prod_singleton] using
        cube_coefficient twoA (a 0) (a 1) (sq 0) (sq 1) (occ[w,0]) (occ[w,1]) total
    · simpa only [er1, Finset.prod_singleton] using
        cube_coefficient twoA (a 1) (a 0) (sq 1) (sq 0) (occ[w,1]) (occ[w,0])
          ((Nat.add_comm _ _).trans total)
  · let e : P ⟶ D[F.X] := dualNumberObj.mk 0 1
    let x : P ⟶ A := dualNumberObj.mk e 0
    let y : P ⟶ A := dualNumberObj.mk 0 1
    have ez : e * e = 0 := by
      simp only [e, dualNumberObj.mk_mul_mk, zero_mul, mul_zero, add_zero,
        ← dualNumberObj.zero_eq_mk]
    have hx : x * x = 0 := by
      change dualNumberObj.mk e 0 * dualNumberObj.mk e 0 = (0 : P ⟶ D[D[F.X]])
      rw [dualNumberObj.mk_mul_mk, ez, mul_zero, zero_mul, add_zero,
        ← dualNumberObj.zero_eq_mk]
    have hy : y * y = 0 := by
      change dualNumberObj.mk (0 : P ⟶ D[F.X]) 1 * dualNumberObj.mk 0 1 = 0
      rw [dualNumberObj.mk_mul_mk]
      simp only [zero_mul, mul_zero, add_zero, ← dualNumberObj.zero_eq_mk]
    have xy : x * y = dualNumberObj.mk 0 e := by
      change dualNumberObj.mk e 0 * dualNumberObj.mk 0 1 = dualNumberObj.mk 0 e
      rw [dualNumberObj.mk_mul_mk, mul_zero, mul_one, zero_mul, add_zero]
    have nz : x * y ≠ 0 := by
      intro h
      rw [xy] at h
      have hs := congrArg (fun z : P ⟶ A ↦ z ≫ dualNumberObj.sndHom D[F.X]) h
      rw [dualNumberObj.mk_sndHom, dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom] at hs
      have ht := congrArg (fun z : P ⟶ D[F.X] ↦ z ≫ dualNumberObj.sndHom F.X) hs
      rw [show e = dualNumberObj.mk 0 1 from rfl, dualNumberObj.mk_sndHom,
        dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom] at ht
      exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa only [map_one, map_zero] using congrArg hF ht)
    exact ⟨x, y, span_pair_powers x y hx hy nz⟩

end CategoryTheory.higherInfinitesimalsTuple
