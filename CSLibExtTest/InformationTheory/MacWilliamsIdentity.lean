/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationTheory.MacWilliamsIdentity
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# MacWilliams identity tests

Binary and ternary length-three repetition codes give explicit dual weight enumerators
through MacWilliams identity.

## References

* F. J. MacWilliams, "A theorem on the distribution of weights in a systematic code",
  Bell System Technical Journal 42 (1963), 79–94 (the general identity).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (draft),
  Exercise 2.36 (the binary case),
  https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/ada-coding-book.pdf.
-/

public section

open scoped BigOperators
open MvPolynomial Cslib.CodingTheory Cslib.CodingTheory.LinearCode

namespace CSLibExtTest.InformationTheory.MacWilliamsIdentity

private def repetitionCode (F : Type*) [Field F] : LinearCode F (Fin 3) :=
  LinearMap.range (LinearMap.pi fun _ : Fin 3 => (LinearMap.id : F →ₗ[F] F))

private noncomputable def repetitionEquiv (F : Type*) [Field F] : F ≃ₗ[F] repetitionCode F :=
  LinearEquiv.ofInjective (LinearMap.pi fun _ : Fin 3 => (LinearMap.id : F →ₗ[F] F))
    (fun _ _ h => congrFun h 0)

private theorem repetition_card (F : Type*) [Field F] [Fintype F] :
    Nat.card (repetitionCode F) = Fintype.card F := by
  rw [← Nat.card_congr (repetitionEquiv F).toEquiv, Nat.card_eq_fintype_card]

private theorem repetition_enumerator (F : Type*) [Field F] [Fintype F] :
    weightEnumerator (repetitionCode F) = X 0 ^ 3 +
      MvPolynomial.C ((Fintype.card F : ℤ) - 1) * X 1 ^ 3 := by
  classical
  let := Fintype.ofFinite (repetitionCode F)
  unfold weightEnumerator
  rw [← (repetitionEquiv F).toEquiv.sum_comp]
  have hnorm (a : F) : hammingNorm (fun _ : Fin 3 => a) = if a = 0 then 0 else 3 := by
    by_cases ha : a = 0 <;> simp [hammingNorm, ha]
  change (∑ a : F, X 0 ^ (3 - hammingNorm (fun _ : Fin 3 => a)) *
    X 1 ^ hammingNorm (fun _ : Fin 3 => a)) = _
  simp_rw [hnorm]
  have hterm (a : F) : X 0 ^ (3 - (if a = 0 then 0 else 3)) *
      X 1 ^ (if a = 0 then 0 else 3) =
      (if a = 0 then (X 0 ^ 3 - X 1 ^ 3 : MvPolynomial (Fin 2) ℤ) else 0) + X 1 ^ 3 := by
    by_cases ha : a = 0 <;> simp [ha]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [map_sub, map_natCast, map_one]
  ring

theorem binary_repetition_dual_weightEnumerator :
    MvPolynomial.map (Int.castRingHom ℚ)
      (weightEnumerator (dual (LinearMap.range
        (LinearMap.pi fun _ : Fin 3 => (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2))))) =
      X 0 ^ 3 + 3 * X 0 * X 1 ^ 2 := by
  change MvPolynomial.map (Int.castRingHom ℚ)
    (weightEnumerator (repetitionCode (ZMod 2)).dual) = _
  rw [macWilliams_identity, repetition_enumerator, repetition_card]
  norm_num [coe_eval₂Hom, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    RingHom.comp_apply, ZMod.card, map_ofNat]
  calc
    (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial (Fin 2) ℚ) *
        ((X 0 + X 1) ^ 3 + (X 0 - X 1) ^ 3) =
      (MvPolynomial.C (1 / 2 : ℚ) * MvPolynomial.C 2) *
        (X 0 ^ 3 + 3 * X 0 * X 1 ^ 2) := by
      simp only [map_ofNat]
      ring
    _ = X 0 ^ 3 + 3 * X 0 * X 1 ^ 2 := by rw [← map_mul]; norm_num

example :
    MvPolynomial.map (Int.castRingHom ℚ) (weightEnumerator (repetitionCode (ZMod 3)).dual) =
      X 0 ^ 3 + 6 * X 0 * X 1 ^ 2 + 2 * X 1 ^ 3 := by
  rw [macWilliams_identity, repetition_enumerator, repetition_card]
  norm_num [coe_eval₂Hom, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    RingHom.comp_apply, ZMod.card, map_ofNat]
  calc
    (MvPolynomial.C (1 / 3 : ℚ) : MvPolynomial (Fin 2) ℚ) *
        ((X 0 + 2 * X 1) ^ 3 + 2 * (X 0 - X 1) ^ 3) =
      (MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.C 3) *
        (X 0 ^ 3 + 6 * X 0 * X 1 ^ 2 + 2 * X 1 ^ 3) := by
      simp only [map_ofNat]
      ring
    _ = X 0 ^ 3 + 6 * X 0 * X 1 ^ 2 + 2 * X 1 ^ 3 := by rw [← map_mul]; norm_num

end CSLibExtTest.InformationTheory.MacWilliamsIdentity
