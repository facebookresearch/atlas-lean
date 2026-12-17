/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.CharZero

import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# MacWilliams identity

The integer weight enumerator and MacWilliams identity for finite linear codes.
The proof factors the finite Fourier transform using an additive character and sums over the code.

## References

* F. J. MacWilliams, "A theorem on the distribution of weights in a systematic code",
  Bell System Technical Journal 42 (1963), 79–94 (the general identity).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (draft),
  Exercise 2.36 (the binary case),
  https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/ada-coding-book.pdf.
-/

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace Cslib.CodingTheory.LinearCode

/-- The integer weight enumerator of a finite linear code, with `X 0` representing `x`
and `X 1` representing `y`: the sum of `x^(n - wt(c)) * y^wt(c)` over its codewords. -/
noncomputable def weightEnumerator {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (code : LinearCode F (Fin n)) : MvPolynomial (Fin 2) ℤ := by
  classical
  letI := Fintype.ofFinite code
  exact ∑ c : code, X 0 ^ (n - hammingNorm (c : Fin n → F)) *
    X 1 ^ hammingNorm (c : Fin n → F)

private theorem prod_weight {F R : Type*} [Field F] [DecidableEq F] [CommMonoid R]
    {n : ℕ} (u : Fin n → F) (x y : R) :
    (∏ i, if u i = 0 then x else y) = x ^ (n - hammingNorm u) * y ^ hammingNorm u := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => u i = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  change (Finset.univ.filter (fun i => u i = 0)).card + hammingNorm u = n at h
  have hz : (Finset.univ.filter (fun i => u i = 0)).card = n - hammingNorm u := by
    omega
  rw [hz]
  rfl

private theorem coordinate_sum {F R : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing R] [IsDomain R] (ψ : AddChar F R) (hψ : ψ.IsPrimitive) (b : F) (x y : R) :
    (∑ a : F, ψ (a * b) * (if a = 0 then x else y)) =
      if b = 0 then x + ((Fintype.card F : R) - 1) * y else x - y := by
  have h : ∀ a : F, ψ (a * b) * (if a = 0 then x else y) =
      (if a = 0 then x - y else 0) + ψ (a * b) * y := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, AddChar.sum_mulShift b hψ]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> ring

private theorem fourier_weight {F R : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing R] [IsDomain R] {n : ℕ} (ψ : AddChar F R) (hψ : ψ.IsPrimitive)
    (v : Fin n → F) (x y : R) :
    (∑ u : Fin n → F, ψ (dotProduct u v) *
      (x ^ (n - hammingNorm u) * y ^ hammingNorm u)) =
      (x + ((Fintype.card F : R) - 1) * y) ^ (n - hammingNorm v) *
        (x - y) ^ hammingNorm v := by
  have hmap (u : Fin n → F) : ψ (dotProduct u v) = ∏ i, ψ (u i * v i) := by
    change ψ (∑ i, u i * v i) = _
    exact congrArg Additive.toMul (map_sum ψ.toAddMonoidHom
      (fun i => u i * v i) Finset.univ)
  simp_rw [hmap, ← prod_weight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => ψ (a * v i) * (if a = 0 then x else y))]
  simp_rw [coordinate_sum ψ hψ]

open scoped Classical in
private theorem code_character_sum {F R : Type*} [Field F]
    [CommRing R] [IsDomain R] {n : ℕ} (C : LinearCode F (Fin n)) [Fintype C]
    (ψ : AddChar F R) (hψ : ψ.IsPrimitive) (u : Fin n → F) :
    (∑ c : C, ψ (dotProduct u (c : Fin n → F))) =
      if u ∈ C.dual then (Fintype.card C : R) else 0 := by
  classical
  let χ := ψ.compAddMonoidHom ((dotForm (F := F) u).comp C.subtype).toAddMonoidHom
  by_cases hu : u ∈ C.dual
  · simp only [hu, ite_true]
    have hzero (c : C) : dotProduct u (c : Fin n → F) = 0 :=
      mem_dual.mp hu c c.property
    simp [hzero]
  · simp only [hu, ite_false]
    change ∑ c : C, χ c = 0
    apply AddChar.sum_eq_zero_of_ne_one
    intro hχ
    rw [mem_dual] at hu
    push Not at hu
    obtain ⟨c, hc, hd⟩ := hu
    apply hψ hd
    ext a
    have h := congrArg (fun θ : AddChar C R => θ (a • (⟨c, hc⟩ : C))) hχ
    simpa [χ, AddChar.mulShift_apply, dotForm_apply, dotProduct_smul,
      smul_eq_mul, mul_comm] using h

open scoped Classical in
private theorem macWilliams_sum {F R : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing R] [IsDomain R] {n : ℕ} (C : LinearCode F (Fin n))
    [Fintype C] [Fintype C.dual] (ψ : AddChar F R) (hψ : ψ.IsPrimitive) (x y : R) :
    (∑ c : C, (x + ((Fintype.card F : R) - 1) * y) ^
      (n - hammingNorm (c : Fin n → F)) * (x - y) ^ hammingNorm (c : Fin n → F)) =
      (Fintype.card C : R) * ∑ u : C.dual,
        x ^ (n - hammingNorm (u : Fin n → F)) * y ^ hammingNorm (u : Fin n → F) := by
  classical
  let f (u : Fin n → F) := x ^ (n - hammingNorm u) * y ^ hammingNorm u
  calc
    _ = ∑ c : C, ∑ u : Fin n → F, ψ (dotProduct u (c : Fin n → F)) * f u := by
      apply Finset.sum_congr rfl
      intro c _
      exact (fourier_weight ψ hψ (c : Fin n → F) x y).symm
    _ = ∑ u : Fin n → F, (∑ c : C, ψ (dotProduct u (c : Fin n → F))) * f u := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = ∑ u : Fin n → F, (if u ∈ C.dual then (Fintype.card C : R) else 0) * f u := by
      simp_rw [code_character_sum C ψ hψ]
    _ = (Fintype.card C : R) * ∑ u : Fin n → F, if u ∈ C.dual then f u else 0 := by
      rw [Finset.mul_sum]
      simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    _ = (Fintype.card C : R) * ∑ u : C.dual, f u := by
      congr 1
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) f

/-- **MacWilliams identity.** Let `F` be a finite field with `q = Fintype.card F` elements
and let `C` be a linear code of finite length `n`. Its dual is taken under the standard
bilinear form `∑ i, u i * v i`. For the integer weight enumerator
`W_C(x, y) = ∑ c ∈ C, x^(n - wt(c)) * y^wt(c)`, the rational polynomial identity is
`W_{C.dual}(x, y) = (1 / |C|) * W_C(x + (q - 1) * y, x - y)`.
The finite-field and finite-length assumptions include the zero code and length zero.

Sources: V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (draft),
Exercise 2.36 (the binary case),
https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/ada-coding-book.pdf;
F. J. MacWilliams, "A theorem on the distribution of weights in a systematic code",
Bell System Technical Journal 42 (1963), 79–94 (the general identity). -/
public theorem macWilliams_identity {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    MvPolynomial.map (Int.castRingHom ℚ) (weightEnumerator C.dual) =
      MvPolynomial.C (1 / (Nat.card C : ℚ)) *
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℚ))
          ![X 0 + MvPolynomial.C ((Fintype.card F : ℚ) - 1) * X 1,
            X 0 - X 1] (weightEnumerator C)
    := by
  classical
  let := Fintype.ofFinite C
  let := Fintype.ofFinite C.dual
  let ψ : AddChar F (MvPolynomial (Fin 2) ℂ) :=
    (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ).toMonoidHom.compAddChar
      (AddChar.FiniteField.primitiveChar_to_Complex F)
  have hψ : ψ.IsPrimitive :=
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F).compMulHom_of_isPrimitive
      (MvPolynomial.C_injective (Fin 2) ℂ)
  have h := macWilliams_sum C ψ hψ (X 0) (X 1)
  apply MvPolynomial.map_injective (Rat.castHom ℂ) (Rat.cast_injective (α := ℂ))
  simp only [weightEnumerator, map_sum, map_mul, map_pow, map_X,
    coe_eval₂Hom, eval₂_X, map_sub, map_add, map_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_div₀, map_one, map_natCast]
  rw [h, ← mul_assoc, ← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ),
    ← map_mul, Nat.card_eq_fintype_card, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), map_one, one_mul]

end Cslib.CodingTheory.LinearCode
