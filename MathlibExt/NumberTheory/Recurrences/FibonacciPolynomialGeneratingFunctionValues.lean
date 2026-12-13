/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.FibonacciLucasPolynomialPell
import MathlibExt.NumberTheory.Recurrences.OddFibonacciLucasPell

/-!
# Polynomial and integer values of Fibonacci and Lucas generating functions

This module characterizes when the generating functions `t / (1 - a * X * t - b * t ^ 2)` and
`(2 - a * X * t) / (1 - a * X * t - b * t ^ 2)` take values in `ℤ[X]` for a rational function
`t ∈ ℚ(X)` when `0 < a`, `0 < b`, and `b ∣ a`. It also characterizes all rational numbers `q` at
which `(2 - a * q) / (1 - a * q - b * q ^ 2)` is an integer.

The Fibonacci polynomial classification reduces a reduced integer polynomial representative of `q`
via polynomial descent along two recurrence steps. The Lucas classifications complete the square
to an odd Pell equation over `ℚ[X]` (via `fibLucasPoly_of_pell_eq`) and over `ℤ` (via
`fibLucas_odd_of_pell_eq`), and split on the four sign combinations of the resulting solutions.

## References

* Yuji Tsuno, *Polynomial Values with Integer Coefficients for the Generating Functions of
  Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024), no. 2, 157–172,
  Theorems 1.2, 1.3, and 1.5.
-/

namespace MetaMathlibExt

open Polynomial

local notation "𝔽[" a ", " b "]" =>
  generalizedFibonacciPolynomial 0 1 (C ((a : ℕ) : ℤ) * X) (C ((b : ℕ) : ℤ))

local notation "𝕃[" a ", " b "]" =>
  generalizedFibonacciPolynomial 2 (C ((a : ℕ) : ℤ) * X) (C ((a : ℕ) : ℤ) * X) (C ((b : ℕ) : ℤ))

local notation:max "ι" p:max => algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.map (Int.castRingHom ℚ) p)

namespace FibPolyGenFun

private lemma iota_C_int (z : ℤ) : (ι (C z) : RatFunc ℚ) = (z : RatFunc ℚ) := by
  rw [Polynomial.map_C, eq_intCast, RatFunc.algebraMap_C, map_intCast]

private lemma iota_C_nat (n : ℕ) : (ι (C (n : ℤ)) : RatFunc ℚ) = (n : RatFunc ℚ) := by
  rw [iota_C_int, Int.cast_natCast]

private lemma iota_X : (ι X : RatFunc ℚ) = RatFunc.X := by
  rw [Polynomial.map_X, RatFunc.algebraMap_X]

private lemma iota_add (p q : ℤ[X]) : (ι (p + q) : RatFunc ℚ) = ι p + ι q := by
  rw [Polynomial.map_add, map_add]

private lemma iota_sub (p q : ℤ[X]) : (ι (p - q) : RatFunc ℚ) = ι p - ι q := by
  rw [Polynomial.map_sub, map_sub]

private lemma iota_mul (p q : ℤ[X]) : (ι (p * q) : RatFunc ℚ) = ι p * ι q := by
  rw [Polynomial.map_mul, map_mul]

private lemma iota_neg (p : ℤ[X]) : (ι (-p) : RatFunc ℚ) = -ι p := by
  rw [Polynomial.map_neg, map_neg]

private lemma iota_pow (p : ℤ[X]) (n : ℕ) : (ι (p ^ n) : RatFunc ℚ) = ι p ^ n := by
  rw [Polynomial.map_pow, map_pow]

private lemma iota_zero : (ι 0 : RatFunc ℚ) = 0 := by
  rw [Polynomial.map_zero, map_zero]

private lemma iota_two : (ι (2 : ℤ[X]) : RatFunc ℚ) = 2 := by
  simp only [Polynomial.map_ofNat, map_ofNat]

private lemma fib_eval_one_pos {a b : ℕ} (ha : 0 < a) (n : ℕ) :
    0 < (𝔽[a, b] (n + 1)).eval 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simpa [generalizedFibonacciPolynomial] using (by exact_mod_cast ha : (0 : ℤ) < a)
  | more n _ _ =>
    rw [show n + 2 + 1 = (n + 1) + 2 by rfl, generalizedFibonacciPolynomial_add_two]
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_one]
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    have hb' : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    positivity

private lemma fib_ne_zero {a b : ℕ} (ha : 0 < a) (n : ℕ) : 𝔽[a, b] (n + 1) ≠ 0 := by
  intro h
  have hp := fib_eval_one_pos (b := b) ha n
  rw [h, eval_zero] at hp
  exact lt_irrefl 0 hp

private lemma lucas_eval_one_pos {a b : ℕ} (ha : 0 < a) (n : ℕ) :
    0 < (𝕃[a, b] n).eval 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using (by exact_mod_cast ha : (0 : ℤ) < a)
  | more n _ _ =>
    rw [generalizedFibonacciPolynomial_add_two]
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_one]
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    have hb' : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    positivity

private lemma lucas_ne_zero {a b : ℕ} (ha : 0 < a) (n : ℕ) : 𝕃[a, b] n ≠ 0 := by
  intro h
  have hp := lucas_eval_one_pos (b := b) ha n
  rw [h, eval_zero] at hp
  exact lt_irrefl 0 hp

private lemma iota_ne_zero {p : ℤ[X]} (hp : p ≠ 0) : (ι p : RatFunc ℚ) ≠ 0 := by
  apply RatFunc.algebraMap_ne_zero
  intro h
  apply hp
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    (h.trans (Polynomial.map_zero _).symm)

private lemma fibPoly_cassini (a b n : ℕ) :
    𝔽[a, b] (n + 1) ^ 2 - 𝔽[a, b] n * 𝔽[a, b] (n + 2) = C ((-(b : ℤ)) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have r₁ := generalizedFibonacciPolynomial_add_two
      (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) n
    have r₂ := generalizedFibonacciPolynomial_add_two
      (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) (n + 1)
    change 𝔽[a, b] (n + 2) ^ 2 - 𝔽[a, b] (n + 1) * 𝔽[a, b] (n + 3) = C ((-(b : ℤ)) ^ (n + 1))
    rw [show n + 3 = (n + 1) + 2 by omega, pow_succ (-(b : ℤ)) n]
    rw [show C ((-(b : ℤ)) ^ n * -(b : ℤ)) = -C ((-(b : ℤ)) ^ n) * C (b : ℤ) by
      rw [C_mul, C_neg]; ring]
    linear_combination 𝔽[a, b] (n + 2) * r₁ - C (b : ℤ) * ih - 𝔽[a, b] (n + 1) * r₂

private lemma fibPoly_even_odd_dvd {a b : ℕ} (hba : b ∣ a) (r : ℕ) :
    C ((b : ℤ) ^ r) ∣ 𝔽[a, b] (2 * r) ∧ C ((b : ℤ) ^ r) ∣ 𝔽[a, b] (2 * r + 1) := by
  obtain ⟨c, hc⟩ := hba
  have hca : C (a : ℤ) * X = C (b : ℤ) * (C (c : ℤ) * X) := by
    rw [hc, Nat.cast_mul, C_mul]
    ring
  have hstep (r n : ℕ) (hx : C ((b : ℤ) ^ r) ∣ 𝔽[a, b] n)
      (hy : C ((b : ℤ) ^ r) ∣ 𝔽[a, b] (n + 1)) :
      C ((b : ℤ) ^ (r + 1)) ∣ 𝔽[a, b] (n + 2) := by
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨C (c : ℤ) * X * v + u, ?_⟩
    rw [generalizedFibonacciPolynomial_add_two, pow_succ', C_mul, hu, hv, hca]
    ring
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨he, ho⟩ := ih
    have he' := hstep r (2 * r) he ho
    have hdvd : C ((b : ℤ) ^ r) ∣ C ((b : ℤ) ^ (r + 1)) := by
      rw [pow_succ', C_mul]
      exact dvd_mul_left _ _
    have he'' : C ((b : ℤ) ^ r) ∣ 𝔽[a, b] (2 * r + 1 + 1) := dvd_trans hdvd he'
    have ho' := hstep r (2 * r + 1) ho he''
    exact ⟨by simpa only [Nat.mul_succ] using he', by simpa only [Nat.mul_succ] using ho'⟩

private lemma lucasPoly_eq (a b n : ℕ) :
    𝕃[a, b] n = 2 * 𝔽[a, b] (n + 1) - C (a : ℤ) * X * 𝔽[a, b] n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n ih₀ ih₁ =>
    rw [generalizedFibonacciPolynomial_add_two, ih₀, ih₁,
      generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ (n + 1),
      generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ n]
    ring

private lemma lucasPoly_succ (a b n : ℕ) :
    2 * 𝕃[a, b] (n + 1) - C (a : ℤ) * X * 𝕃[a, b] n =
      ((C (a : ℤ) * X) ^ 2 + C (4 * (b : ℤ))) * 𝔽[a, b] n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one =>
    change 2 * 𝕃[a, b] (0 + 2) - C (a : ℤ) * X * 𝕃[a, b] 1 = _
    simp only [generalizedFibonacciPolynomial_add_two, Nat.zero_add,
      generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one]
    rw [C_mul, map_ofNat C 4]
    ring
  | more n ih₀ ih₁ =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega]
    simp only [generalizedFibonacciPolynomial_add_two] at ih₁ ⊢
    linear_combination C (a : ℤ) * X * ih₁ + C (b : ℤ) * ih₀

private lemma lucasPoly_cassini (a b n : ℕ) :
    𝕃[a, b] (n + 1) ^ 2 - 𝕃[a, b] n * 𝕃[a, b] (n + 2) =
      -((C (a : ℤ) * X) ^ 2 + C (4 * (b : ℤ))) * C ((-(b : ℤ)) ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, pow_zero, C_1, mul_one,
      generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one,
      generalizedFibonacciPolynomial_add_two]
    rw [C_mul, map_ofNat C 4]
    ring
  | succ n ih =>
    have r₁ := generalizedFibonacciPolynomial_add_two
      (2 : ℤ[X]) (C (a : ℤ) * X) (C (a : ℤ) * X) (C (b : ℤ)) n
    have r₂ := generalizedFibonacciPolynomial_add_two
      (2 : ℤ[X]) (C (a : ℤ) * X) (C (a : ℤ) * X) (C (b : ℤ)) (n + 1)
    change 𝕃[a, b] (n + 2) ^ 2 - 𝕃[a, b] (n + 1) * 𝕃[a, b] (n + 3) =
      -((C (a : ℤ) * X) ^ 2 + C (4 * (b : ℤ))) * C ((-(b : ℤ)) ^ (n + 1))
    rw [show n + 3 = (n + 1) + 2 by omega, pow_succ (-(b : ℤ)) n]
    rw [show C ((-(b : ℤ)) ^ n * -(b : ℤ)) = -C ((-(b : ℤ)) ^ n) * C (b : ℤ) by
      rw [C_mul, C_neg]; ring]
    linear_combination 𝕃[a, b] (n + 2) * r₁ - C (b : ℤ) * ih - 𝕃[a, b] (n + 1) * r₂

private lemma fibPoly_add_eq_mul_lucasPoly_sub (a b : ℕ) {m n : ℕ} (hnm : n ≤ m) :
    𝔽[a, b] (m + n) = 𝔽[a, b] m * 𝕃[a, b] n - C ((-(b : ℤ)) ^ n) * 𝔽[a, b] (m - n) := by
  apply eq_sub_of_add_eq
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnm)
    simp only [pow_one, C_neg, Nat.succ_sub_one, generalizedFibonacciPolynomial_one]
    linear_combination generalizedFibonacciPolynomial_add_two
      (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) k
  | more n ih₀ ih₁ =>
    have h₀ := ih₀ (by omega)
    have h₁ := ih₁ (by omega)
    rw [← Nat.add_assoc] at h₁
    have hback := generalizedFibonacciPolynomial_add_two
      (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) (m - (n + 2))
    rw [show m - (n + 2) + 2 = m - n by omega,
      show m - (n + 2) + 1 = m - (n + 1) by omega] at hback
    have hL := generalizedFibonacciPolynomial_add_two
      (2 : ℤ[X]) (C (a : ℤ) * X) (C (a : ℤ) * X) (C (b : ℤ)) n
    rw [← Nat.add_assoc, generalizedFibonacciPolynomial_add_two, hL]
    simp only [pow_succ, C_mul, C_neg] at h₁ ⊢
    linear_combination C (a : ℤ) * X * h₁ + C (b : ℤ) * h₀ -
      (C ((-(b : ℤ)) ^ n) * C (b : ℤ)) * hback

private lemma two_mul_fibPoly_add (a b m n : ℕ) :
    2 * 𝔽[a, b] (m + n) = 𝔽[a, b] m * 𝕃[a, b] n + 𝕃[a, b] m * 𝔽[a, b] n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one =>
    rw [lucasPoly_eq a b m]
    simp only [generalizedFibonacciPolynomial_one]
    ring
  | more n ih₀ ih₁ =>
    have hL := generalizedFibonacciPolynomial_add_two
      (2 : ℤ[X]) (C (a : ℤ) * X) (C (a : ℤ) * X) (C (b : ℤ)) n
    rw [show m + (n + 1) = m + n + 1 by omega] at ih₁
    rw [show m + (n + 2) = m + n + 2 by omega,
      generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ (m + n),
      generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ n, hL]
    linear_combination C (a : ℤ) * X * ih₁ + C (b : ℤ) * ih₀

private lemma fibPoly_two_mul (a b r : ℕ) :
    𝔽[a, b] (2 * r) = 𝔽[a, b] r * 𝕃[a, b] r := by
  have h := two_mul_fibPoly_add a b r r
  rw [show r + r = 2 * r by omega] at h
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
  linear_combination h

private lemma fibPoly_two_mul_add_one_add (a b r : ℕ) :
    𝔽[a, b] (2 * r + 1) + C ((b : ℤ) ^ r) =
      if Even r then 𝔽[a, b] (r + 1) * 𝕃[a, b] r else 𝔽[a, b] r * 𝕃[a, b] (r + 1) := by
  have hadd := fibPoly_add_eq_mul_lucasPoly_sub a b (m := r + 1) (n := r) (by omega)
  rw [show r + 1 + r = 2 * r + 1 by omega, show r + 1 - r = 1 by omega,
    generalizedFibonacciPolynomial_one, mul_one] at hadd
  have h2 := two_mul_fibPoly_add a b (r + 1) r
  rw [show r + 1 + r = 2 * r + 1 by omega] at h2
  by_cases hr : Even r
  · rw [ite_eq_left hr]
    rw [hr.neg_pow] at hadd
    linear_combination hadd
  · have hodd : Odd r := Nat.not_even_iff_odd.mp hr
    rw [ite_eq_right hr]
    rw [hodd.neg_pow, C_neg] at hadd
    linear_combination h2 - hadd

private lemma fibPoly_two_mul_add_one_sub (a b r : ℕ) :
    𝔽[a, b] (2 * r + 1) - C ((b : ℤ) ^ r) =
      if Even r then 𝔽[a, b] r * 𝕃[a, b] (r + 1) else 𝔽[a, b] (r + 1) * 𝕃[a, b] r := by
  have hadd := fibPoly_add_eq_mul_lucasPoly_sub a b (m := r + 1) (n := r) (by omega)
  rw [show r + 1 + r = 2 * r + 1 by omega, show r + 1 - r = 1 by omega,
    generalizedFibonacciPolynomial_one, mul_one] at hadd
  have h2 := two_mul_fibPoly_add a b (r + 1) r
  rw [show r + 1 + r = 2 * r + 1 by omega] at h2
  by_cases hr : Even r
  · rw [ite_eq_left hr]
    rw [hr.neg_pow] at hadd
    linear_combination h2 - hadd
  · have hodd : Odd r := Nat.not_even_iff_odd.mp hr
    rw [ite_eq_right hr]
    rw [hodd.neg_pow, C_neg] at hadd
    linear_combination hadd

private lemma lucasPoly_odd_eq (a b r : ℕ) :
    𝕃[a, b] (2 * r + 1) =
      C (a : ℤ) * X * 𝔽[a, b] (2 * r + 1) + 2 * C (b : ℤ) * 𝔽[a, b] (2 * r) := by
  have h₁ := lucasPoly_eq a b (2 * r + 1)
  have h₂ := generalizedFibonacciPolynomial_add_two
    (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) (2 * r)
  linear_combination h₁ + 2 * h₂

private lemma lucasPoly_odd_add_eq (a b r : ℕ) :
    𝕃[a, b] (2 * r + 1) + C (a : ℤ) * X * 𝔽[a, b] (2 * r + 1) = 2 * 𝔽[a, b] (2 * r + 2) := by
  have h₁ := lucasPoly_eq a b (2 * r + 1)
  linear_combination h₁

private lemma fibPoly_dvd_fib_mul_lucas {a b : ℕ} (hba : b ∣ a) (i : ℕ) :
    C ((-(b : ℤ)) ^ i) ∣ 𝔽[a, b] (i + 1) * 𝕃[a, b] i := by
  rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show r + r = 2 * r by omega]
    obtain ⟨he, ho⟩ := fibPoly_even_odd_dvd hba r
    have hL : C ((b : ℤ) ^ r) ∣ 𝕃[a, b] (2 * r) := by
      rw [lucasPoly_eq]
      exact dvd_sub (ho.mul_left _) (he.mul_left _)
    have hprod := mul_dvd_mul ho hL
    rw [← C_mul, ← pow_add, show r + r = 2 * r by omega] at hprod
    rw [Even.neg_pow (even_two_mul r)]
    exact hprod
  · obtain ⟨_, ho⟩ := fibPoly_even_odd_dvd hba r
    obtain ⟨he', _⟩ := fibPoly_even_odd_dvd hba (r + 1)
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega] at he'
    have hL : C ((b : ℤ) ^ r) ∣ 𝕃[a, b] (2 * r + 1) := by
      rw [lucasPoly_eq]
      have hsub : C ((b : ℤ) ^ r) ∣ C ((b : ℤ) ^ (r + 1)) := by
        rw [pow_succ', C_mul]; exact dvd_mul_left _ _
      exact dvd_sub ((hsub.trans he').mul_left _) (ho.mul_left _)
    have hprod := mul_dvd_mul he' hL
    rw [← C_mul, ← pow_add, show r + 1 + r = 2 * r + 1 by omega] at hprod
    rw [Odd.neg_pow (odd_two_mul_add_one r), C_neg]
    exact neg_dvd.mpr hprod

private lemma fibPoly_dvd_lucas_mul_fib {a b : ℕ} (hba : b ∣ a) (i : ℕ) :
    C ((-(b : ℤ)) ^ i) ∣ 𝕃[a, b] (i + 1) * 𝔽[a, b] i := by
  rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show r + r = 2 * r by omega]
    obtain ⟨he, ho⟩ := fibPoly_even_odd_dvd hba r
    obtain ⟨he', _⟩ := fibPoly_even_odd_dvd hba (r + 1)
    rw [show 2 * (r + 1) = 2 * r + 2 by omega] at he'
    have hL : C ((b : ℤ) ^ r) ∣ 𝕃[a, b] (2 * r + 1) := by
      rw [lucasPoly_eq]
      have hsub : C ((b : ℤ) ^ r) ∣ C ((b : ℤ) ^ (r + 1)) := by
        rw [pow_succ', C_mul]; exact dvd_mul_left _ _
      exact dvd_sub ((hsub.trans he').mul_left _) (ho.mul_left _)
    have hprod := mul_dvd_mul hL he
    rw [← C_mul, ← pow_add, show r + r = 2 * r by omega] at hprod
    rw [Even.neg_pow (even_two_mul r)]
    exact hprod
  · obtain ⟨_, ho⟩ := fibPoly_even_odd_dvd hba r
    obtain ⟨he', ho'⟩ := fibPoly_even_odd_dvd hba (r + 1)
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega] at he'
    rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 by omega] at ho'
    have hL : C ((b : ℤ) ^ (r + 1)) ∣ 𝕃[a, b] (2 * r + 1 + 1) := by
      rw [lucasPoly_eq]
      exact dvd_sub (ho'.mul_left _) (he'.mul_left _)
    have hprod := mul_dvd_mul hL ho
    rw [← C_mul, ← pow_add, show r + 1 + r = 2 * r + 1 by omega] at hprod
    rw [Odd.neg_pow (odd_two_mul_add_one r), C_neg]
    exact neg_dvd.mpr hprod

private noncomputable def polyForm (a b : ℕ) (u v : ℤ[X]) : ℤ[X] :=
  v ^ 2 - C (a : ℤ) * X * u * v - C (b : ℤ) * u ^ 2

private lemma polyForm_advance {a b : ℕ} {c : ℤ} (hc : (a : ℤ) = b * c) (u v : ℤ[X]) :
    polyForm a b (u + C c * X * v) (v + C (a : ℤ) * X * (u + C c * X * v)) =
      polyForm a b u v := by
  unfold polyForm
  rw [hc, C_mul]
  ring

private lemma polyForm_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {u v : ℤ[X]}
    (hv : v ≠ 0) : polyForm a b u v ≠ 0 := by
  by_cases hu : u = 0
  · simp [polyForm, hu, hv]
  intro h
  have hmap : (v.map (Int.castRingHom ℚ)) ^ 2 -
      C (a : ℚ) * X * (u.map (Int.castRingHom ℚ)) * (v.map (Int.castRingHom ℚ)) -
      C (b : ℚ) * (u.map (Int.castRingHom ℚ)) ^ 2 = 0 := by
    have h0 := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
    rw [polyForm, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, Polynomial.map_zero,
      eq_intCast (Int.castRingHom ℚ), eq_intCast (Int.castRingHom ℚ),
      Int.cast_natCast, Int.cast_natCast] at h0
    exact h0
  let u' : ℚ[X] := u.map (Int.castRingHom ℚ)
  let v' : ℚ[X] := v.map (Int.castRingHom ℚ)
  have hu' : u' ≠ 0 := fun h0 =>
    hu (Polynomial.map_injective _ Int.cast_injective (h0.trans (Polynomial.map_zero _).symm))
  have hsq : (2 * v' - C (a : ℚ) * X * u') ^ 2 =
      (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * u' ^ 2 := by
    change v' ^ 2 - C (a : ℚ) * X * u' * v' - C (b : ℚ) * u' ^ 2 = 0 at hmap
    rw [C_pow, C_mul, map_ofNat]
    linear_combination 4 * hmap
  let P₁ : ℚ[X] := 2 * v' - C (a : ℚ) * X * u'
  let g := GCDMonoid.gcd P₁ u'
  have hg₀ : g ≠ 0 := gcd_ne_zero_of_right hu'
  let P₂ := P₁ / g
  let Q₂ := u' / g
  have hQ₂ : Q₂ ≠ 0 := right_div_gcd_ne_zero hu'
  have hcop : IsCoprime P₂ Q₂ := isCoprime_div_gcd_div_gcd hu'
  have hP₁ : P₁ = g * P₂ :=
    (EuclideanDomain.mul_div_cancel' hg₀ (GCDMonoid.gcd_dvd_left P₁ u')).symm
  have hQ₁ : u' = g * Q₂ :=
    (EuclideanDomain.mul_div_cancel' hg₀ (GCDMonoid.gcd_dvd_right P₁ u')).symm
  have hsq₂ : P₂ ^ 2 = (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * Q₂ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg₀)
    calc
      g ^ 2 * P₂ ^ 2 = P₁ ^ 2 := by rw [hP₁]; ring
      _ = (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * u' ^ 2 := hsq
      _ = g ^ 2 * ((C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * Q₂ ^ 2) := by
        rw [hQ₁]; ring
  have hdvd : Q₂ ^ 2 ∣ P₂ ^ 2 := ⟨C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ)), by rw [hsq₂, mul_comm]⟩
  have hunit : IsUnit (Q₂ ^ 2) := by
    obtain ⟨s, t, hst⟩ := hcop.pow_left.pow_right
    refine isUnit_of_dvd_one ?_
    rw [← hst]
    exact dvd_add (dvd_mul_of_dvd_right hdvd s) (dvd_mul_left _ t)
  have hdegQ : Q₂.natDegree = 0 := by
    have h0 := natDegree_eq_zero_of_isUnit hunit
    rw [natDegree_pow] at h0
    omega
  let q₀ : ℚ := Q₂.coeff 0
  have hQ₂C : Q₂ = C q₀ := eq_C_of_natDegree_eq_zero hdegQ
  have hq₀ : q₀ ≠ 0 := by
    intro h0
    apply hQ₂
    rw [hQ₂C, h0, C_0]
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hrhs : P₂ ^ 2 = C (q₀ ^ 2 * (a : ℚ) ^ 2) * X ^ 2 + C (q₀ ^ 2 * 4 * (b : ℚ)) := by
    rw [hsq₂, hQ₂C]
    simp only [C_pow, C_mul, map_ofNat]
    ring
  have hdeg_rhs : (C (q₀ ^ 2 * (a : ℚ) ^ 2) * X ^ 2 + C (q₀ ^ 2 * 4 * (b : ℚ))).natDegree = 2 := by
    rw [natDegree_add_C, natDegree_C_mul_X_pow 2 _ (mul_ne_zero (pow_ne_zero 2 hq₀)
      (pow_ne_zero 2 ha'))]
  have hdegP : P₂.natDegree = 1 := by
    have h := congrArg natDegree hrhs
    rw [natDegree_pow, hdeg_rhs] at h
    omega
  have hP₂C : P₂ = C (P₂.coeff 1) * X + C (P₂.coeff 0) := by
    ext n
    rcases n with - | - | n
    · simp
    · simp
    · simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero,
        coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [hP₂C] at hrhs
  have hrhs' : C ((P₂.coeff 1) ^ 2) * X ^ 2 + C (2 * P₂.coeff 1 * P₂.coeff 0) * X +
      C ((P₂.coeff 0) ^ 2) = C (q₀ ^ 2 * (a : ℚ) ^ 2) * X ^ 2 + C (q₀ ^ 2 * 4 * (b : ℚ)) := by
    rw [← hrhs]
    simp only [C_pow, C_mul, map_ofNat]
    ring
  have hc2 : (P₂.coeff 1) ^ 2 = q₀ ^ 2 * (a : ℚ) ^ 2 := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 2) hrhs'
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    linear_combination h
  have hc1 : 2 * P₂.coeff 1 * P₂.coeff 0 = 0 := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 1) hrhs'
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    rcases h with h0 | h0 <;> simp [h0]
  have hc0 : (P₂.coeff 0) ^ 2 = q₀ ^ 2 * 4 * (b : ℚ) := by
    have h := congrArg (fun p : ℚ[X] => p.coeff 0) hrhs'
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h
    linear_combination h
  have hp₁ : P₂.coeff 1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hc2
    exact mul_ne_zero (pow_ne_zero 2 hq₀) (pow_ne_zero 2 ha') hc2.symm
  have hp₀ : P₂.coeff 0 = 0 := by
    rcases mul_eq_zero.mp hc1 with h0 | h0
    · exact absurd ((mul_eq_zero.mp h0).resolve_left (by norm_num)) hp₁
    · exact h0
  rw [hp₀, zero_pow (by decide)] at hc0
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq₀) (by norm_num)) hb' hc0.symm

private lemma exists_int_poly_pair {q : RatFunc ℚ} (hq : q ≠ 0) :
    ∃ u v : ℤ[X], u ≠ 0 ∧ v ≠ 0 ∧ 0 < v.leadingCoeff ∧
      IsCoprime u.content v.content ∧
      IsCoprime (u.map (Int.castRingHom ℚ)) (v.map (Int.castRingHom ℚ)) ∧
      q = ι u / ι v := by
  let n := q.num
  let d := q.denom
  have hn : n ≠ 0 := RatFunc.num_ne_zero hq
  have hd : d ≠ 0 := RatFunc.denom_ne_zero q
  have hcop_nd : IsCoprime n d := RatFunc.isCoprime_num_denom q
  have hqnd : algebraMap ℚ[X] (RatFunc ℚ) n / algebraMap ℚ[X] (RatFunc ℚ) d = q :=
    RatFunc.num_div_denom q
  let u₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) n
  let v₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) d
  obtain ⟨c₁, hc₁, hspec₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) n
  obtain ⟨c₂, hc₂, hspec₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) d
  have hspec₁' : u₀.map (Int.castRingHom ℚ) = C (c₁ : ℚ) * n := by
    rw [algebraMap_int_eq] at hspec₁
    ext i
    have hi := congrArg (fun p : ℚ[X] => p.coeff i) hspec₁
    rw [AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul] at hi
    rw [hi, coeff_C_mul]
  have hspec₂' : v₀.map (Int.castRingHom ℚ) = C (c₂ : ℚ) * d := by
    rw [algebraMap_int_eq] at hspec₂
    ext i
    have hi := congrArg (fun p : ℚ[X] => p.coeff i) hspec₂
    rw [AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul] at hi
    rw [hi, coeff_C_mul]
  have hc₁' : c₁ ≠ 0 := nonZeroDivisors.ne_zero hc₁
  have hc₂' : c₂ ≠ 0 := nonZeroDivisors.ne_zero hc₂
  let c : ℤ := c₁ * c₂
  have hc' : c ≠ 0 := mul_ne_zero hc₁' hc₂'
  let u₁ : ℤ[X] := C c₂ * u₀
  let v₁ : ℤ[X] := C c₁ * v₀
  have hu₁_map : u₁.map (Int.castRingHom ℚ) = C (c : ℚ) * n := by
    dsimp [u₁, c]
    rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, hspec₁', Int.cast_mul, C_mul]
    ring
  have hv₁_map : v₁.map (Int.castRingHom ℚ) = C (c : ℚ) * d := by
    dsimp [v₁, c]
    rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, hspec₂', Int.cast_mul, C_mul]
    ring
  have hu₁ : u₁ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hu₁_map
    exact mul_ne_zero (C_ne_zero.mpr (Int.cast_ne_zero.mpr hc')) hn hu₁_map.symm
  have hv₁ : v₁ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hv₁_map
    exact mul_ne_zero (C_ne_zero.mpr (Int.cast_ne_zero.mpr hc')) hd hv₁_map.symm
  let g : ℤ := Int.gcd u₁.content v₁.content
  have hg_pos : 0 < g := by
    have hv₁c : v₁.content ≠ 0 := mt content_eq_zero_iff.mp hv₁
    have hg0 : Int.gcd u₁.content v₁.content ≠ 0 := by
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      exact hv₁c h0.2
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hg0)
  obtain ⟨u₂, hu₂⟩ := dvd_content_iff_C_dvd.mp (Int.gcd_dvd_left u₁.content v₁.content)
  obtain ⟨v₂, hv₂⟩ := dvd_content_iff_C_dvd.mp (Int.gcd_dvd_right u₁.content v₁.content)
  have hu₂_ne : u₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu₂
    exact hu₁ hu₂
  have hv₂_ne : v₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hv₂
    exact hv₁ hv₂
  have hcop₂ : IsCoprime u₂.content v₂.content := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    let k := Int.gcd u₂.content v₂.content
    have hku : (g * k : ℤ) ∣ u₁.content := by
      rw [dvd_content_iff_C_dvd, C_mul, hu₂]
      exact mul_dvd_mul_left (C g) (dvd_content_iff_C_dvd.mp (Int.gcd_dvd_left _ _))
    have hkv : (g * k : ℤ) ∣ v₁.content := by
      rw [dvd_content_iff_C_dvd, C_mul, hv₂]
      exact mul_dvd_mul_left (C g) (dvd_content_iff_C_dvd.mp (Int.gcd_dvd_right _ _))
    have hgk : (g * k : ℤ) ∣ g := Int.dvd_coe_gcd hku hkv
    obtain ⟨m, hm⟩ := hgk
    have hkm : 1 = (k : ℤ) * m := mul_left_cancel₀ hg_pos.ne' (by linear_combination hm)
    have hk1 : k ∣ 1 := by
      simpa using Int.natAbs_dvd_natAbs.mpr ⟨m, hkm⟩
    exact Nat.dvd_one.mp hk1
  have mk_pair : ∀ (s : ℤ) (hs : s ≠ 0) (u v : ℤ[X]),
      u.map (Int.castRingHom ℚ) = C ((s : ℚ) / g) * n →
      v.map (Int.castRingHom ℚ) = C ((s : ℚ) / g) * d →
      IsCoprime u.content v.content → 0 < v.leadingCoeff → u ≠ 0 → v ≠ 0 →
      ∃ u' v' : ℤ[X], u' ≠ 0 ∧ v' ≠ 0 ∧ 0 < v'.leadingCoeff ∧
        IsCoprime u'.content v'.content ∧
        IsCoprime (u'.map (Int.castRingHom ℚ)) (v'.map (Int.castRingHom ℚ)) ∧
        q = ι u' / ι v' := by
    intro s hs u v hum hvm hcopv hvpos hu0 hv0
    refine ⟨u, v, hu0, hv0, hvpos, hcopv, ?_, ?_⟩
    · let α : ℚ := (s : ℚ) / g
      have hα : α ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hs) (Int.cast_ne_zero.mpr hg_pos.ne')
      obtain ⟨x, y, hxy⟩ := hcop_nd
      refine ⟨C α⁻¹ * x, C α⁻¹ * y, ?_⟩
      rw [hum, hvm]
      calc
        C α⁻¹ * x * (C α * n) + C α⁻¹ * y * (C α * d)
            = (C α⁻¹ * C α) * (x * n + y * d) := by ring
        _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hα, C_1, hxy, mul_one]
    · rw [← hqnd, hum, hvm]
      let α : ℚ := (s : ℚ) / g
      have hα : α ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hs) (Int.cast_ne_zero.mpr hg_pos.ne')
      have hCα : algebraMap ℚ[X] (RatFunc ℚ) (C α) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hα)
      rw [map_mul, map_mul, mul_div_mul_left _ _ hCα]
  have hCg : C (g : ℚ) = (C g).map (Int.castRingHom ℚ) := by rw [Polynomial.map_C, eq_intCast]
  have hu₂_map : u₂.map (Int.castRingHom ℚ) = C ((c : ℚ) / g) * n := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (Int.cast_ne_zero.mpr hg_pos.ne'))
    conv_lhs => rw [hCg, ← Polynomial.map_mul, ← hu₂]
    rw [hu₁_map, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hg_pos.ne')]
  have hv₂_map : v₂.map (Int.castRingHom ℚ) = C ((c : ℚ) / g) * d := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (Int.cast_ne_zero.mpr hg_pos.ne'))
    conv_lhs => rw [hCg, ← Polynomial.map_mul, ← hv₂]
    rw [hv₁_map, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hg_pos.ne')]
  rcases lt_trichotomy v₂.leadingCoeff 0 with hv₂_neg | hv₂_zero | hv₂_pos
  · have hcu : Associated (-u₂).content u₂.content := by
      have h := associated_content_C_mul (-1 : ℤ) u₂
      rw [C_neg, C_1, neg_mul, one_mul] at h
      exact h.trans ⟨(-1 : ℤˣ), by simp⟩
    have hcv : Associated (-v₂).content v₂.content := by
      have h := associated_content_C_mul (-1 : ℤ) v₂
      rw [C_neg, C_1, neg_mul, one_mul] at h
      exact h.trans ⟨(-1 : ℤˣ), by simp⟩
    have hcop_neg : IsCoprime (-u₂).content (-v₂).content := by
      obtain ⟨x, y, hxy⟩ := hcop₂
      obtain ⟨k₁, hk₁⟩ := hcu.dvd
      obtain ⟨k₂, hk₂⟩ := hcv.dvd
      rw [hk₁, hk₂] at hxy
      exact ⟨x * k₁, y * k₂, by linear_combination hxy⟩
    refine mk_pair (-c) (neg_ne_zero.mpr hc') (-u₂) (-v₂) ?_ ?_ hcop_neg
      (by simpa [leadingCoeff_neg] using hv₂_neg) (neg_ne_zero.mpr hu₂_ne)
      (neg_ne_zero.mpr hv₂_ne)
    · rw [Polynomial.map_neg, hu₂_map, Int.cast_neg, neg_div, C_neg, neg_mul]
    · rw [Polynomial.map_neg, hv₂_map, Int.cast_neg, neg_div, C_neg, neg_mul]
  · exact absurd (leadingCoeff_eq_zero.mp hv₂_zero) hv₂_ne
  · exact mk_pair c hc' u₂ v₂ hu₂_map hv₂_map hcop₂ hv₂_pos hu₂_ne hv₂_ne

private def polyMatches (a b : ℕ) (u v : ℤ[X]) (n : ℕ) : Prop :=
  u * 𝔽[a, b] (n + 1) = v * 𝔽[a, b] n

private lemma polyMatches_advance {a b n : ℕ} {c : ℤ} (hc : (a : ℤ) = b * c)
    {u v : ℤ[X]} (h : polyMatches a b u v n) :
    polyMatches a b (u + C c * X * v) (v + C (a : ℤ) * X * (u + C c * X * v)) (n + 2) := by
  unfold polyMatches at h ⊢
  rw [show n + 2 + 1 = (n + 1) + 2 by rfl,
    generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ (n + 1),
    generalizedFibonacciPolynomial_add_two (0 : ℤ[X]) 1 _ _ n]
  rw [hc, C_mul] at h ⊢
  linear_combination C (b : ℤ) * h

private lemma poly_descent {a b : ℕ} {c k : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : (a : ℤ) = b * c) (u v : ℤ[X]) (hu : 0 ≤ u.leadingCoeff)
    (hv : 0 < v.leadingCoeff) (hf : polyForm a b u v = C k)
    (hkv : C k ∣ v) (hka : k ∣ a) :
    ∃ n : ℕ, polyMatches a b u v n := by
  by_cases hu₀ : u = 0
  · exact ⟨0, by simp [polyMatches, hu₀]⟩
  have hu_pos : 0 < u.leadingCoeff := lt_of_le_of_ne hu (leadingCoeff_ne_zero.mpr hu₀).symm
  have hv₀ : v ≠ 0 := leadingCoeff_ne_zero.mp hv.ne'
  have ha' : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha.ne'
  have hb' : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hb.ne'
  have hAdeg : (C (a : ℤ) * X).natDegree = 1 := natDegree_C_mul_X _ ha'
  have hAne : C (a : ℤ) * X ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [hAdeg]; decide)
  have hT₁deg : (C (a : ℤ) * X * u * v).natDegree = 1 + u.natDegree + v.natDegree := by
    rw [natDegree_mul (mul_ne_zero hAne hu₀) hv₀, natDegree_mul hAne hu₀, hAdeg]
  have hvdeg : v.natDegree = u.natDegree + 1 := by
    have hsum : v ^ 2 = C (a : ℤ) * X * u * v + (C (b : ℤ) * u ^ 2 + C k) := by
      unfold polyForm at hf
      linear_combination hf
    have hdeg := congrArg natDegree hsum
    rw [natDegree_pow] at hdeg
    have hT₂le : (C (b : ℤ) * u ^ 2 + C k).natDegree ≤ 2 * u.natDegree := by
      rw [natDegree_add_C, natDegree_C_mul hb', natDegree_pow]
    by_contra hne
    rcases lt_trichotomy v.natDegree (u.natDegree + 1) with hlt | hne' | hgt
    · by_cases hveq : v.natDegree = u.natDegree
      · have hlt2 : (C (b : ℤ) * u ^ 2 + C k).natDegree <
            (C (a : ℤ) * X * u * v).natDegree := by omega
        rw [natDegree_add_eq_left_of_natDegree_lt hlt2, hT₁deg] at hdeg
        omega
      · have hT₂eq : (C (b : ℤ) * u ^ 2 + C k).natDegree = 2 * u.natDegree := by
          rw [natDegree_add_C, natDegree_C_mul hb', natDegree_pow]
        by_cases hlt1 : (C (a : ℤ) * X * u * v).natDegree <
            (C (b : ℤ) * u ^ 2 + C k).natDegree
        · rw [natDegree_add_eq_right_of_natDegree_lt hlt1, hT₂eq] at hdeg
          omega
        · have hTeq : 1 + u.natDegree + v.natDegree = 2 * u.natDegree := by omega
          have hu1 : 1 ≤ u.natDegree := by omega
          have hc := congrArg (fun p : ℤ[X] => p.coeff (2 * u.natDegree)) hsum
          have hv2lt : (v ^ 2).natDegree < 2 * u.natDegree := by
            rw [natDegree_pow]; omega
          rw [coeff_eq_zero_of_natDegree_lt hv2lt, coeff_add] at hc
          have hc1' : (C (a : ℤ) * X * u * v).coeff (2 * u.natDegree) =
              (a : ℤ) * u.leadingCoeff * v.leadingCoeff := by
            rw [← hTeq, ← hT₁deg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_mul,
              leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
          have hltdeg : (C k).degree < (C (b : ℤ) * u ^ 2).degree := by
            apply degree_lt_degree
            rw [natDegree_C, natDegree_C_mul hb', natDegree_pow]
            omega
          have hc2' : (C (b : ℤ) * u ^ 2 + C k).coeff (2 * u.natDegree) =
              (b : ℤ) * u.leadingCoeff ^ 2 := by
            rw [← hT₂eq, coeff_natDegree, leadingCoeff_add_of_degree_lt' hltdeg,
              leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow]
          rw [hc1', hc2'] at hc
          have ha0 : (0 : ℤ) < a := Int.natCast_pos.mpr ha
          have hb0 : (0 : ℤ) < b := Int.natCast_pos.mpr hb
          have hpos1 : 0 < (a : ℤ) * u.leadingCoeff * v.leadingCoeff :=
            mul_pos (mul_pos ha0 hu_pos) hv
          have hpos2 : 0 < (b : ℤ) * u.leadingCoeff ^ 2 := mul_pos hb0 (sq_pos_of_pos hu_pos)
          linarith only [hc, hpos1, hpos2]
    · exact hne hne'
    · have hle := natDegree_add_le (C (a : ℤ) * X * u * v) (C (b : ℤ) * u ^ 2 + C k)
      rw [← hdeg, hT₁deg] at hle
      omega
  let s := v - C (a : ℤ) * X * u
  have hvs : v * s = C (b : ℤ) * u ^ 2 + C k := by
    dsimp only [s]
    unfold polyForm at hf
    linear_combination hf
  by_cases hs₀ : s = 0
  · refine ⟨1, ?_⟩
    unfold polyMatches
    change u * 𝔽[a, b] (0 + 2) = v * 𝔽[a, b] 1
    have hsv : v = C (a : ℤ) * X * u := sub_eq_zero.mp hs₀
    simp only [generalizedFibonacciPolynomial_add_two, Nat.zero_add,
      generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one]
    rw [hsv]
    ring
  have hudeg : 1 ≤ u.natDegree := by
    by_contra! h0
    have hu0' : u.natDegree = 0 := by omega
    have hdeg := congrArg natDegree hvs
    rw [natDegree_mul hv₀ hs₀, natDegree_add_C, natDegree_C_mul hb', natDegree_pow,
      hu0', hvdeg] at hdeg
    omega
  have hsdeg : s.natDegree = u.natDegree - 1 := by
    have hdeg := congrArg natDegree hvs
    rw [natDegree_mul hv₀ hs₀, natDegree_add_C, natDegree_C_mul hb', natDegree_pow, hvdeg] at hdeg
    omega
  have hs_pos : 0 < s.leadingCoeff := by
    have hlt : (C k).degree < (C (b : ℤ) * u ^ 2).degree := by
      apply degree_lt_degree
      rw [natDegree_C, natDegree_C_mul hb', natDegree_pow]
      omega
    have hlead := congrArg leadingCoeff hvs
    rw [leadingCoeff_mul, leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_mul,
      leadingCoeff_C, leadingCoeff_pow] at hlead
    have hpos : 0 < (b : ℤ) * u.leadingCoeff ^ 2 := by positivity
    have hpos' : 0 < v.leadingCoeff * s.leadingCoeff := by rw [hlead]; exact hpos
    exact pos_of_mul_pos_right hpos' hv.le
  let t := u - C c * X * s
  have hds : C k ∣ s := by
    have hka' : C k ∣ C (a : ℤ) := map_dvd C hka
    dsimp only [s]
    exact dvd_sub hkv ((hka'.mul_right X).mul_right u)
  have hst : C (b : ℤ) * u * t = s ^ 2 - C k := by
    dsimp only [t, s] at hvs ⊢
    rw [show C (a : ℤ) = C (b : ℤ) * C c by rw [hc, C_mul]] at hvs ⊢
    linear_combination -hvs
  by_cases ht₀ : t = 0
  · refine ⟨2, ?_⟩
    unfold polyMatches
    change u * 𝔽[a, b] (1 + 2) = v * 𝔽[a, b] (0 + 2)
    have htu : u = C c * X * s := sub_eq_zero.mp ht₀
    have htv : v = s + C (a : ℤ) * X * u := by dsimp [s]; ring
    simp only [generalizedFibonacciPolynomial_add_two, Nat.zero_add,
      generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one]
    rw [htv, htu, hc, C_mul]
    ring
  have hsdeg1 : 1 ≤ s.natDegree := by
    by_contra! h0
    have hs0' : s.natDegree = 0 := by omega
    have hdeg := congrArg natDegree hst
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hb') hu₀) ht₀,
      natDegree_mul (C_ne_zero.mpr hb') hu₀, natDegree_C, zero_add,
      natDegree_sub_C, natDegree_pow, hs0'] at hdeg
    omega
  have htdeg : t.natDegree < u.natDegree := by
    have hdeg := congrArg natDegree hst
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hb') hu₀) ht₀,
      natDegree_mul (C_ne_zero.mpr hb') hu₀, natDegree_C, zero_add,
      natDegree_sub_C, natDegree_pow, hsdeg] at hdeg
    omega
  have ht_pos : 0 < t.leadingCoeff := by
    have hlt : (C k).degree < (s ^ 2).degree := by
      apply degree_lt_degree
      rw [natDegree_C, natDegree_pow]
      omega
    have hlead := congrArg leadingCoeff hst
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_pow] at hlead
    have hpos : 0 < s.leadingCoeff ^ 2 := sq_pos_of_pos hs_pos
    have hbu : 0 < (b : ℤ) * u.leadingCoeff := by positivity
    have hpos' : 0 < (b : ℤ) * u.leadingCoeff * t.leadingCoeff := by rw [hlead]; exact hpos
    exact pos_of_mul_pos_right hpos' hbu.le
  have htu : t + C c * X * s = u := sub_add_cancel ..
  have hsv : s + C (a : ℤ) * X * u = v := sub_add_cancel ..
  have hfts : polyForm a b t s = C k := by
    have he := polyForm_advance hc t s
    rw [htu, hsv] at he
    exact he.symm.trans hf
  obtain ⟨n, hn⟩ := poly_descent ha hb hc t s ht_pos.le hs_pos hfts hds hka
  exact ⟨n + 2, by simpa only [htu, hsv] using polyMatches_advance hc hn⟩
termination_by u.natDegree
decreasing_by omega

private lemma polyGenFun_denom_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (q : RatFunc ℚ) :
    1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2 ≠ 0 := by
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨u, v, _, hv₀, _, _, _, rfl⟩ := exists_int_poly_pair hq
  have hv' : (ι v : RatFunc ℚ) ≠ 0 := iota_ne_zero hv₀
  have hform : (ι (polyForm a b u v) : RatFunc ℚ) ≠ 0 :=
    iota_ne_zero (polyForm_ne_zero ha hb hv₀)
  have heq : 1 - (a : RatFunc ℚ) * RatFunc.X * (ι u / ι v) - (b : RatFunc ℚ) * (ι u / ι v) ^ 2 =
      ι (polyForm a b u v) / (ι v) ^ 2 := by
    unfold polyForm
    simp only [iota_sub, iota_pow, iota_mul, iota_C_nat, iota_X]
    field_simp [hv']
  rw [heq]
  exact div_ne_zero hform (pow_ne_zero 2 hv')

private lemma fibPolyGenFun_reflect {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {q : RatFunc ℚ}
    (hq : q ≠ 0) :
    (-1 / ((b : RatFunc ℚ) * q)) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * (-1 / ((b : RatFunc ℚ) * q)) -
          (b : RatFunc ℚ) * (-1 / ((b : RatFunc ℚ) * q)) ^ 2) =
      q / (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) := by
  have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hD := polyGenFun_denom_ne_zero ha hb q
  have hD' := polyGenFun_denom_ne_zero ha hb (-1 / ((b : RatFunc ℚ) * q))
  have hbq : (b : RatFunc ℚ) * q ≠ 0 := mul_ne_zero hb' hq
  rw [div_eq_div_iff hD' hD]
  field_simp [hb', hq, hbq]
  ring

private lemma lucasPolyGenFun_reflect {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {q : RatFunc ℚ}
    (hq : q ≠ 0) :
    (2 - (a : RatFunc ℚ) * RatFunc.X * (-1 / ((b : RatFunc ℚ) * q))) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * (-1 / ((b : RatFunc ℚ) * q)) -
          (b : RatFunc ℚ) * (-1 / ((b : RatFunc ℚ) * q)) ^ 2) =
      2 - (2 - (a : RatFunc ℚ) * RatFunc.X * q) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) := by
  have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hD := polyGenFun_denom_ne_zero ha hb q
  have hD' := polyGenFun_denom_ne_zero ha hb (-1 / ((b : RatFunc ℚ) * q))
  have hbq : (b : RatFunc ℚ) * q ≠ 0 := mul_ne_zero hb' hq
  have hsub : 2 - (2 - (a : RatFunc ℚ) * RatFunc.X * q) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) =
      (2 * (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) -
        (2 - (a : RatFunc ℚ) * RatFunc.X * q)) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) := by
    rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  rw [hsub, div_eq_div_iff hD' hD]
  field_simp [hb', hq, hbq]
  ring

private lemma fibPolyGenFun_of_pos_leading {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ∣ a)
    {u v : ℤ[X]} (_hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu_pos : 0 < u.leadingCoeff)
    (hv_pos : 0 < v.leadingCoeff) (hcop_c : IsCoprime u.content v.content)
    (hcop_q : IsCoprime (u.map (Int.castRingHom ℚ)) (v.map (Int.castRingHom ℚ)))
    {P : ℤ[X]}
    (hP : (ι u / ι v) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * (ι u / ι v) - (b : RatFunc ℚ) * (ι u / ι v) ^ 2) =
      ι P) :
    ∃ i : ℕ, ι u / ι v = ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1)) := by
  have hv' : (ι v : RatFunc ℚ) ≠ 0 := iota_ne_zero hv0
  have hform_ne : polyForm a b u v ≠ 0 := polyForm_ne_zero ha hb hv0
  have heq : (ι u / ι v) /
      (1 - (a : RatFunc ℚ) * RatFunc.X * (ι u / ι v) - (b : RatFunc ℚ) * (ι u / ι v) ^ 2) =
      ι (u * v) / ι (polyForm a b u v) := by
    unfold polyForm
    simp only [iota_sub, iota_pow, iota_mul, iota_C_nat, iota_X]
    field_simp [hv']
  rw [heq, div_eq_iff (iota_ne_zero hform_ne), ← iota_mul] at hP
  have huv : u * v = P * polyForm a b u v := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    exact RatFunc.algebraMap_injective ℚ hP
  let H := polyForm a b u v
  change u * v = P * H at huv
  let u' := u.map (Int.castRingHom ℚ)
  let v' := v.map (Int.castRingHom ℚ)
  let H' := H.map (Int.castRingHom ℚ)
  have hH'dvd : H' ∣ u' * v' := by
    refine ⟨P.map (Int.castRingHom ℚ), ?_⟩
    have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) huv
    rw [Polynomial.map_mul, Polynomial.map_mul] at hm
    exact hm.trans (mul_comm _ _)
  have hH'def : H' = v' ^ 2 - C (a : ℚ) * X * u' * v' - C (b : ℚ) * u' ^ 2 := by
    dsimp only [H', H, u', v']
    rw [polyForm, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
      eq_intCast (Int.castRingHom ℚ), eq_intCast (Int.castRingHom ℚ),
      Int.cast_natCast, Int.cast_natCast]
  have hcop_H'u' : IsCoprime H' u' := by
    rw [show H' = v' ^ 2 - u' * (C (a : ℚ) * X * v' + C (b : ℚ) * u') by rw [hH'def]; ring,
      IsCoprime.sub_mul_left_left_iff]
    exact hcop_q.symm.pow_left
  have hH'v' : H' ∣ v' := hcop_H'u'.dvd_of_dvd_mul_left hH'dvd
  have hH'bu' : H' ∣ C (b : ℚ) * u' ^ 2 := by
    rw [show C (b : ℚ) * u' ^ 2 = v' * (v' - C (a : ℚ) * X * u') - H' by rw [hH'def]; ring]
    exact dvd_sub (hH'v'.mul_right _) dvd_rfl
  have hH'b : H' ∣ C (b : ℚ) := (hcop_H'u'.pow_right (n := 2)).dvd_of_dvd_mul_right hH'bu'
  have hb' : (C (b : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr hb.ne')
  have hHdeg : H.natDegree = 0 := by
    have hle := natDegree_le_of_dvd hH'b hb'
    rw [natDegree_C, natDegree_map_eq_of_injective Int.cast_injective H] at hle
    omega
  let k : ℤ := H.coeff 0
  have hHC : H = C k := eq_C_of_natDegree_eq_zero hHdeg
  have hk_ne : k ≠ 0 := by
    intro h0
    apply hform_ne
    change H = 0
    rw [hHC, h0, C_0]
  have hcop_ku : IsCoprime k u.content := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp_gcd : (p : ℤ) ∣ (Int.gcd k u.content : ℤ) := Int.natCast_dvd.mpr hpd
    have hpk : (p : ℤ) ∣ k := hp_gcd.trans (Int.gcd_dvd_left k u.content)
    have hpu : (p : ℤ) ∣ u.content := hp_gcd.trans (Int.gcd_dvd_right k u.content)
    have hpH : C (p : ℤ) ∣ H := by
      rw [hHC]
      exact map_dvd C hpk
    have hp_u : C (p : ℤ) ∣ u := dvd_content_iff_C_dvd.mp hpu
    have hp_v2 : C (p : ℤ) ∣ v ^ 2 := by
      rw [show v ^ 2 = H + C (a : ℤ) * X * u * v + C (b : ℤ) * u ^ 2 by
        dsimp [H]; unfold polyForm; ring]
      exact dvd_add (dvd_add hpH ((hp_u.mul_left _).mul_right _))
        ((hp_u.trans (dvd_pow_self u (by decide))).mul_left _)
    have hp_vc2 : (p : ℤ) ∣ v.content ^ 2 := by
      have hc := dvd_content_iff_C_dvd.mpr hp_v2
      rwa [pow_two, content_mul, ← pow_two] at hc
    have hp_vc : (p : ℤ) ∣ v.content := by
      apply Int.natCast_dvd.mpr
      exact hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hp_vc2)
    have hpg : p ∣ Int.gcd u.content v.content := Int.natCast_dvd.mp (Int.dvd_coe_gcd hpu hp_vc)
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_c] at hpg
    exact hp.ne_one (Nat.dvd_one.mp hpg)
  have hkv : C k ∣ v := by
    rw [dvd_content_iff_C_dvd.symm]
    have hkuv : k ∣ u.content * v.content := by
      have hc : (C k).content ∣ (u * v).content := by
        rw [← hHC, huv, content_mul]
        exact dvd_mul_left _ _
      rw [content_mul, content_C] at hc
      exact (normalize_associated k).symm.dvd.trans hc
    exact hcop_ku.dvd_of_dvd_mul_left hkuv
  have hkb : k ∣ (b : ℤ) := by
    have hCkb : C k ∣ C (b : ℤ) * u ^ 2 := by
      rw [show C (b : ℤ) * u ^ 2 = v * (v - C (a : ℤ) * X * u) - H by
        dsimp [H]; unfold polyForm; ring, hHC]
      exact dvd_sub (hkv.mul_right _) dvd_rfl
    have hkb' : k ∣ (b : ℤ) * u.content ^ 2 := by
      obtain ⟨w, hw⟩ := hCkb
      have hc : (C k).content ∣ (C (b : ℤ) * u ^ 2).content := by
        rw [hw, content_mul]
        exact dvd_mul_right _ _
      rw [content_C, content_C_mul, pow_two, content_mul, ← pow_two] at hc
      exact (normalize_associated k).symm.dvd.trans
        (hc.trans (mul_dvd_mul_right (normalize_associated (b : ℤ)).dvd _))
    exact (hcop_ku.pow_right (n := 2)).dvd_of_dvd_mul_right hkb'
  obtain ⟨c, hc⟩ := hba
  have hc' : (a : ℤ) = b * c := by exact_mod_cast hc
  have hka : k ∣ (a : ℤ) := hkb.trans ⟨c, hc'⟩
  obtain ⟨i, hi⟩ := poly_descent ha hb hc' u v hu_pos.le hv_pos hHC hkv hka
  refine ⟨i, ?_⟩
  rw [div_eq_div_iff hv' (iota_ne_zero (fib_ne_zero ha i)), ← iota_mul, ← iota_mul]
  apply congrArg (algebraMap ℚ[X] (RatFunc ℚ) ∘ Polynomial.map (Int.castRingHom ℚ))
  unfold polyMatches at hi
  exact hi.trans (mul_comm _ _)

private lemma fibPolyGenFun_mem_forward {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ∣ a)
    {q : RatFunc ℚ}
    (h : ∃ P : ℤ[X], q / (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) = ι P) :
    (∃ i : ℕ, q = ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) ∨
      ∃ i : ℕ, 0 < i ∧ q = -ι (𝔽[a, b] (i + 1)) / ((b : RatFunc ℚ) * ι (𝔽[a, b] i)) := by
  by_cases hq : q = 0
  · exact Or.inl ⟨0, by simp [hq]⟩
  obtain ⟨P, hP⟩ := h
  obtain ⟨u, v, hu0, hv0, hv_pos, hcop_c, hcop_q, rfl⟩ := exists_int_poly_pair hq
  rcases lt_trichotomy u.leadingCoeff 0 with hu_neg | hu_zero | hu_pos
  · let q' := -1 / ((b : RatFunc ℚ) * (ι u / ι v))
    have hq' : q' ≠ 0 := by
      apply div_ne_zero (by norm_num)
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') hq
    have hP' : q' / (1 - (a : RatFunc ℚ) * RatFunc.X * q' - (b : RatFunc ℚ) * q' ^ 2) = ι P := by
      rw [fibPolyGenFun_reflect ha hb hq]
      exact hP
    obtain ⟨u', v', hu'0, hv'0, hv'_pos, hcop'_c, hcop'_q, hq'eq⟩ := exists_int_poly_pair hq'
    have hu'_pos : 0 < u'.leadingCoeff := by
      have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have hbu_ne : -C (b : ℤ) * u ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (Int.natCast_ne_zero.mpr hb.ne'))) hu0
      have hrel : (ι u' : RatFunc ℚ) / ι v' = ι v / ι (-C (b : ℤ) * u) := by
        rw [← hq'eq]
        dsimp [q']
        rw [iota_mul, iota_neg, iota_C_nat]
        field_simp [hb', iota_ne_zero hu0, iota_ne_zero hv0]
      have hcross : u'.map (Int.castRingHom ℚ) * ((-C (b : ℤ) * u).map (Int.castRingHom ℚ)) =
          v'.map (Int.castRingHom ℚ) * v.map (Int.castRingHom ℚ) := by
        apply RatFunc.algebraMap_injective ℚ
        rw [map_mul, map_mul]
        have h' := (div_eq_div_iff (iota_ne_zero hv'0) (iota_ne_zero hbu_ne)).mp hrel
        linear_combination h'
      have hlead := congrArg leadingCoeff hcross
      rw [leadingCoeff_mul, leadingCoeff_mul,
        leadingCoeff_map_of_injective Int.cast_injective,
        leadingCoeff_map_of_injective Int.cast_injective,
        leadingCoeff_map_of_injective Int.cast_injective,
        leadingCoeff_map_of_injective Int.cast_injective] at hlead
      have hlead' : u'.leadingCoeff * (-C (b : ℤ) * u).leadingCoeff =
          v'.leadingCoeff * v.leadingCoeff := by
        apply (Int.cast_injective (α := ℚ))
        push_cast
        simpa only [eq_intCast] using hlead
      have hbu_pos : 0 < (-C (b : ℤ) * u).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_neg, leadingCoeff_C]
        have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
        nlinarith only [hb0, hu_neg]
      have hu'_pos : 0 < u'.leadingCoeff := by
        have hpos' : 0 < u'.leadingCoeff * (-C (b : ℤ) * u).leadingCoeff := by
          rw [hlead']
          exact mul_pos hv'_pos hv_pos
        exact pos_of_mul_pos_left hpos' hbu_pos.le
      exact hu'_pos
    rw [hq'eq] at hP'
    obtain ⟨i, hi⟩ := fibPolyGenFun_of_pos_leading ha hb hba hu'0 hv'0 hu'_pos hv'_pos
      hcop'_c hcop'_q hP'
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [generalizedFibonacciPolynomial_zero, iota_zero, zero_div] at hi
      exact hq' (hq'eq.trans hi)
    refine Or.inr ⟨i, Nat.pos_of_ne_zero hi0, ?_⟩
    have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hFi : (ι (𝔽[a, b] i) : RatFunc ℚ) ≠ 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      exact iota_ne_zero (fib_ne_zero ha j)
    have hFi1 : (ι (𝔽[a, b] (i + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha i)
    have hqq' : (ι u / ι v) = -1 / ((b : RatFunc ℚ) * q') := by
      dsimp [q']
      field_simp [hb', hq]
    rw [hqq', hq'eq, hi]
    field_simp [hb', hFi, hFi1]
  · exact absurd (leadingCoeff_eq_zero.mp hu_zero) hu0
  · exact Or.inl (fibPolyGenFun_of_pos_leading ha hb hba hu0 hv0 hu_pos hv_pos hcop_c hcop_q hP)

private lemma evalGenFun_denom_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ∣ a)
    (q : ℚ) : 1 - (a : ℚ) * q - b * q ^ 2 ≠ 0 := by
  intro h
  by_cases hq0 : q = 0
  · simp [hq0] at h
  let p := q.num
  let r : ℤ := q.den
  have hr : 0 < r := Int.natCast_pos.mpr q.den_pos
  have hqr : (p : ℚ) / r = q := by simpa [p, r] using q.num_div_den
  rw [← hqr] at h
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz : r ^ 2 - (a : ℤ) * p * r - b * p ^ 2 = 0 := by
    apply (Int.cast_injective (α := ℚ))
    push_cast
    field_simp [hrq] at h
    linear_combination h
  have hp : p ≠ 0 := by
    intro hp0
    rw [hp0] at hz
    nlinarith only [hz, hr]
  have hsq : (2 * r - a * p) ^ 2 = (a ^ 2 + 4 * b) * p ^ 2 := by linear_combination 4 * hz
  let x := (2 * r - a * p).natAbs
  let y := p.natAbs
  have hy : 0 < y := Int.natAbs_pos.mpr hp
  have hxy : x ^ 2 = (a ^ 2 + 4 * b) * y ^ 2 := by
    apply Int.natCast_inj.mp
    push_cast
    dsimp only [x, y]
    rw [Int.natAbs_sq, Int.natAbs_sq]
    exact hsq
  let d : ℚ := (x : ℚ) / y
  have hd2 : d ^ 2 = ((a ^ 2 + 4 * b : ℕ) : ℚ) := by
    dsimp [d]
    have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    field_simp [hy']
    have hq := congrArg (Nat.cast (R := ℚ)) hxy
    push_cast at hq ⊢
    linear_combination hq
  have hden : d.den = 1 := by
    have hden' := congrArg Rat.den hd2
    rw [Rat.den_pow, Rat.den_natCast] at hden'
    exact (Nat.pow_eq_one.mp hden').resolve_right (by decide)
  have hdnum : (d.num : ℚ) = d := Rat.intCast_num_of_den_eq_one hden
  let m : ℕ := d.num.natAbs
  have hm : m ^ 2 = a ^ 2 + 4 * b := by
    apply Int.natCast_inj.mp
    push_cast
    dsimp only [m]
    rw [Int.natAbs_sq]
    apply (Int.cast_injective (α := ℚ))
    push_cast
    have hq : d ^ 2 = (a : ℚ) ^ 2 + 4 * (b : ℚ) := by
      rw [hd2]
      push_cast
      rfl
    rw [hdnum]
    exact hq
  obtain ⟨c, hc⟩ := hba
  have hc0 : 0 < c := by
    by_contra! h0
    simp [show c = 0 by omega] at hc
    omega
  by_cases hc1 : c = 1
  · subst hc1
    rw [mul_one] at hc
    rw [hc] at hm
    rcases Nat.lt_trichotomy b 2 with hb1 | hb2 | _
    · have hb1' : b = 1 := by omega
      subst hb1'
      rcases le_or_gt m 2 with hm2 | hm2 <;> nlinarith
    · rw [hb2] at hm
      rcases le_or_gt m 3 with hm3 | hm3 <;> nlinarith
    · have hlo : b + 1 < m := by nlinarith
      have hhi : m < b + 2 := by nlinarith
      omega
  · have hc2 : 2 ≤ c := by omega
    have h4b : 4 * b ≤ 2 * a := by
      calc
        4 * b = 2 * (2 * b) := by ring
        _ ≤ 2 * (b * c) := by nlinarith only [hc2]
        _ = 2 * a := by rw [hc]
    have hlo : a < m := by nlinarith
    have hhi : m < a + 1 := by nlinarith
    omega

private lemma evalGenFun_reflect {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ∣ a)
    {q : ℚ} (hq : q ≠ 0) :
    (2 - (a : ℚ) * (-1 / (b * q))) /
        (1 - a * (-1 / (b * q)) - b * (-1 / (b * q)) ^ 2) =
      2 - (2 - a * q) / (1 - a * q - b * q ^ 2) := by
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hD := evalGenFun_denom_ne_zero ha hb hba q
  have hD' := evalGenFun_denom_ne_zero ha hb hba (-1 / (b * q))
  have hbq : (b : ℚ) * q ≠ 0 := mul_ne_zero hb' hq
  have hsub : 2 - (2 - (a : ℚ) * q) / (1 - a * q - b * q ^ 2) =
      (2 * (1 - a * q - b * q ^ 2) - (2 - a * q)) / (1 - a * q - b * q ^ 2) := by
    rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  rw [hsub, div_eq_div_iff hD' hD]
  field_simp [hb', hq, hbq]
  ring

end FibPolyGenFun

open FibPolyGenFun

@[expose] public section

/-- **Integer-polynomial values of the Fibonacci polynomial generating function.** Let $a$ and $b$
be positive integers with $b \mid a$, let $F_i(x) \in \mathbb{Z}[x]$ be the polynomials with
$F_0 = 0$, $F_1 = 1$ and $F_{i+2} = ax\,F_{i+1} + b\,F_i$ for all $i \ge 0$, and let
$f(x, t) = t / (1 - axt - bt^2)$. For a rational function $q(x) \in \mathbb{Q}(x)$, the rational
function $f(x, q(x))$ is a polynomial with integer coefficients if and only if
$q(x) = F_i(x) / F_{i+1}(x)$ for some $i \in \mathbb{N}$ or
$q(x) = -F_{i+1}(x) / (b F_i(x))$ for some $i \ge 1$.

Source: Yuji Tsuno, *Polynomial Values with Integer Coefficients for the Generating Functions of
Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024), Article tsuno05142024, Theorem 1.2
(`fq-2024-tsuno05142024-thm-1.2`). -/
public theorem fibonacciPolyGenFun_mem_intPoly_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ∣ a) (q : RatFunc ℚ) :
    (∃ P : ℤ[X], q / (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) = ι P) ↔
      (∃ i : ℕ, q = ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) ∨
        ∃ i : ℕ, 0 < i ∧ q = -ι (𝔽[a, b] (i + 1)) / ((b : RatFunc ℚ) * ι (𝔽[a, b] i)) := by
  constructor
  · exact fibPolyGenFun_mem_forward ha hb hba
  · have forward_ratio (i : ℕ) :
        ∃ P : ℤ[X], (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) /
            (1 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) -
              (b : RatFunc ℚ) * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) ^ 2) = ι P := by
      have hF₁ : (ι (𝔽[a, b] (i + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha i)
      have hcas : C ((-(b : ℤ)) ^ i) ∣ 𝔽[a, b] (i + 1) * 𝔽[a, b] i := by
        rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show r + r = 2 * r by omega]
          obtain ⟨he, ho⟩ := fibPoly_even_odd_dvd hba r
          have hp := mul_dvd_mul ho he
          rw [← C_mul, ← pow_add, show r + r = 2 * r by omega] at hp
          rw [Even.neg_pow (even_two_mul r)]
          exact hp
        · obtain ⟨_, ho⟩ := fibPoly_even_odd_dvd hba r
          obtain ⟨he', _⟩ := fibPoly_even_odd_dvd hba (r + 1)
          rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega] at he'
          have hp := mul_dvd_mul he' ho
          rw [← C_mul, ← pow_add, show r + 1 + r = 2 * r + 1 by omega] at hp
          rw [Odd.neg_pow (odd_two_mul_add_one r), C_neg]
          exact neg_dvd.mpr hp
      obtain ⟨P, hP⟩ := hcas
      refine ⟨P, ?_⟩
      have hden_id : 𝔽[a, b] (i + 1) ^ 2 - C (a : ℤ) * X * 𝔽[a, b] i * 𝔽[a, b] (i + 1) -
          C (b : ℤ) * 𝔽[a, b] i ^ 2 = C ((-(b : ℤ)) ^ i) := by
        have hc := fibPoly_cassini a b i
        have hr := generalizedFibonacciPolynomial_add_two
          (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) i
        linear_combination hc + 𝔽[a, b] i * hr
      have hden_ne : (ι (C ((-(b : ℤ)) ^ i)) : RatFunc ℚ) ≠ 0 :=
        iota_ne_zero (C_ne_zero.mpr (pow_ne_zero _
          (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hb.ne'))))
      have hdiv : 1 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) -
          (b : RatFunc ℚ) * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) ^ 2 =
          ι (C ((-(b : ℤ)) ^ i)) / (ι (𝔽[a, b] (i + 1))) ^ 2 := by
        rw [← hden_id]
        simp only [iota_sub, iota_pow, iota_mul, iota_C_nat, iota_X]
        field_simp [hF₁]
      have hdiv' : (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) /
          (ι (C ((-(b : ℤ)) ^ i)) / (ι (𝔽[a, b] (i + 1))) ^ 2) =
          ι (𝔽[a, b] (i + 1) * 𝔽[a, b] i) / ι (C ((-(b : ℤ)) ^ i)) := by
        rw [iota_mul]
        field_simp [hF₁, hden_ne]
      rw [hdiv, hdiv', div_eq_iff hden_ne, ← iota_mul, hP, mul_comm]
    rintro (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact forward_ratio i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      let q' : RatFunc ℚ := ι (𝔽[a, b] (j + 1)) / ι (𝔽[a, b] (j + 2))
      have hF₀ : (ι (𝔽[a, b] (j + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha j)
      have hF₁ : (ι (𝔽[a, b] (j + 2)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha (j + 1))
      have hq' : q' ≠ 0 := div_ne_zero hF₀ hF₁
      have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have href : -ι (𝔽[a, b] (j + 2)) / ((b : RatFunc ℚ) * ι (𝔽[a, b] (j + 1))) =
          -1 / ((b : RatFunc ℚ) * q') := by
        dsimp [q']
        field_simp [hb', hF₀, hF₁]
      rw [href, fibPolyGenFun_reflect ha hb hq']
      exact forward_ratio (j + 1)

/-- **Integer-polynomial values of the Lucas polynomial generating function.** Let $a, b \in
\mathbb{N}$ with $0 < a$ and $b \mid a$ (so $0 < b$). Let $F_i(x), L_i(x) \in \mathbb{Z}[x]$ be the
polynomials with
$F_0 = 0$, $F_1 = 1$, $L_0 = 2$, $L_1 = ax$ and $G_{i+2} = ax\,G_{i+1} + b\,G_i$ for $G = F, L$
and all $i \ge 0$, and let $l(x, t) = (2 - axt) / (1 - axt - bt^2)$. For a rational function
$q(x) \in \mathbb{Q}(x)$, the rational function $l(x, q(x))$ is a polynomial with integer
coefficients if and only if $q(x)$ is one of $F_i(x) / F_{i+1}(x)$, $L_i(x) / L_{i+1}(x)$ and
$-L_{i+1}(x) / (b L_i(x))$ for some $i \in \mathbb{N}$, or $q(x) = -F_{i+1}(x) / (b F_i(x))$ for
some $i \ge 1$.

Source: Yuji Tsuno, *Polynomial Values with Integer Coefficients for the Generating Functions of
Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024), Article tsuno05142024, Theorem 1.3
(`fq-2024-tsuno05142024-thm-1.3`). -/
public theorem lucasPolyGenFun_mem_intPoly_iff {a b : ℕ} (ha : 0 < a) (hba : b ∣ a)
    (q : RatFunc ℚ) :
    (∃ P : ℤ[X], (2 - (a : RatFunc ℚ) * RatFunc.X * q) /
        (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) = ι P) ↔
      (∃ i : ℕ, q = ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1)) ∨
          q = ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1)) ∨
          q = -ι (𝕃[a, b] (i + 1)) / ((b : RatFunc ℚ) * ι (𝕃[a, b] i))) ∨
        ∃ i : ℕ, 0 < i ∧ q = -ι (𝔽[a, b] (i + 1)) / ((b : RatFunc ℚ) * ι (𝔽[a, b] i)) := by
  have hb : 0 < b := Nat.pos_of_dvd_of_pos hba ha
  have hb' : (b : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  constructor
  · rintro ⟨P, hP⟩
    have hD := polyGenFun_denom_ne_zero ha hb q
    have hPeq : 2 - (a : RatFunc ℚ) * RatFunc.X * q =
        ι P * (1 - (a : RatFunc ℚ) * RatFunc.X * q - (b : RatFunc ℚ) * q ^ 2) :=
      (div_eq_iff hD).mp hP
    by_cases hP0 : P = 0
    · subst hP0
      rw [iota_zero, zero_mul, sub_eq_zero] at hPeq
      have hAX : (a : RatFunc ℚ) * RatFunc.X ≠ 0 := by
        simpa [iota_C_nat, iota_X, iota_mul] using
          iota_ne_zero (mul_ne_zero (C_ne_zero.mpr (Int.natCast_ne_zero.mpr ha.ne')) X_ne_zero)
      refine Or.inl ⟨0, Or.inr (Or.inl ?_)⟩
      rw [generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one,
        iota_two, iota_mul, iota_C_nat, iota_X]
      exact (eq_div_iff hAX).mpr (by linear_combination -hPeq)
    let R : RatFunc ℚ := (a : RatFunc ℚ) * RatFunc.X * (ι P - 1) + 2 * (b : RatFunc ℚ) * ι P * q
    have hRsq : R ^ 2 = ((a : RatFunc ℚ) ^ 2 * RatFunc.X ^ 2 + 4 * (b : RatFunc ℚ)) *
        (ι P - 1) ^ 2 - 4 * (b : RatFunc ℚ) := by
      dsimp only [R]
      linear_combination 4 * (b : RatFunc ℚ) * ι P * hPeq
    let Q₀ : ℚ[X] := (P - 1).map (Int.castRingHom ℚ)
    let M : ℚ[X] := (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * Q₀ ^ 2 +
      C (4 * (-(b : ℚ)) ^ 1)
    have hRM : R ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) M := by
      rw [hRsq]
      dsimp only [M, Q₀]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
        Polynomial.map_sub, Polynomial.map_one, RatFunc.algebraMap_X, pow_one, map_natCast]
      ring
    have hRden : R.denom = 1 := by
      rw [← (RatFunc.monic_denom R).isUnit_iff]
      have hnum : R.num ^ 2 = M * R.denom ^ 2 := by
        apply RatFunc.algebraMap_injective ℚ
        rw [map_pow, map_mul, map_pow, ← hRM]
        have hnd := RatFunc.num_div_denom R
        have hd0 : algebraMap ℚ[X] (RatFunc ℚ) R.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R)
        have h' : algebraMap ℚ[X] (RatFunc ℚ) R.num = R * algebraMap ℚ[X] (RatFunc ℚ) R.denom :=
          (div_eq_iff hd0).mp hnd
        rw [h']
        ring
      have hdvd : R.denom ^ 2 ∣ R.num ^ 2 := ⟨M, by rw [hnum, mul_comm]⟩
      have hcop : IsCoprime (R.num ^ 2) (R.denom ^ 2) :=
        (RatFunc.isCoprime_num_denom R).pow_left.pow_right
      obtain ⟨s, t, hst⟩ := hcop
      have hunit2 : IsUnit (R.denom ^ 2) :=
        isUnit_of_dvd_one (hst ▸ dvd_add (dvd_mul_of_dvd_right hdvd s) (dvd_mul_left _ t))
      exact isUnit_of_dvd_unit (dvd_pow_self _ (by decide)) hunit2
    let P₀ : ℚ[X] := R.num
    have hR : algebraMap ℚ[X] (RatFunc ℚ) P₀ = R := by
      simpa [P₀, hRden] using RatFunc.num_div_denom R
    have hpell₀ : P₀ ^ 2 - (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * Q₀ ^ 2 =
        C (4 * (-(b : ℚ)) ^ 1) := by
      apply RatFunc.algebraMap_injective ℚ
      rw [map_sub, map_pow, map_mul, map_pow, hR, hRsq]
      dsimp only [Q₀]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
        Polynomial.map_sub, Polynomial.map_one, RatFunc.algebraMap_X, pow_one, map_natCast]
      ring
    let P₁ : ℚ[X] := if 0 ≤ P₀.leadingCoeff then P₀ else -P₀
    let Q₁ : ℚ[X] := if 0 ≤ Q₀.leadingCoeff then Q₀ else -Q₀
    have hP₁ : 0 ≤ P₁.leadingCoeff := by
      dsimp only [P₁]
      split_ifs with h
      · exact h
      · rw [leadingCoeff_neg]; linarith
    have hQ₁ : 0 ≤ Q₁.leadingCoeff := by
      dsimp only [Q₁]
      split_ifs with h
      · exact h
      · rw [leadingCoeff_neg]; linarith
    have hpell₁ : P₁ ^ 2 - (C ((a : ℚ) ^ 2) * X ^ 2 + C (4 * (b : ℚ))) * Q₁ ^ 2 =
        C (4 * (-(b : ℚ)) ^ 1) := by
      have hp1 : P₁ ^ 2 = P₀ ^ 2 := by dsimp [P₁]; split_ifs <;> ring
      have hq1 : Q₁ ^ 2 = Q₀ ^ 2 := by dsimp [Q₁]; split_ifs <;> ring
      rw [hp1, hq1]
      exact hpell₀
    obtain ⟨n, hLn, hFn, hn⟩ := fibLucasPoly_of_pell_eq ha hb hP₁ hQ₁ (r₀ := 1) (by decide) hpell₁
    let r := n / 2
    have hnr : n = 2 * r + 1 := by omega
    rw [hnr] at hLn hFn
    have hrdiv : (2 * r + 1) / 2 = r := by omega
    rw [hrdiv] at hLn hFn
    let B : RatFunc ℚ := (b : RatFunc ℚ) ^ r
    have hB : B ≠ 0 := pow_ne_zero r hb'
    have hPne : (ι P : RatFunc ℚ) ≠ 0 := iota_ne_zero hP0
    have hBP : B * ι P ≠ 0 := mul_ne_zero hB hPne
    have hLn' : B * algebraMap ℚ[X] (RatFunc ℚ) P₁ = ι (𝕃[a, b] (2 * r + 1)) := by
      have := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hLn
      simpa only [map_mul, RatFunc.algebraMap_C, map_pow, map_natCast] using this
    have hFn' : B * algebraMap ℚ[X] (RatFunc ℚ) Q₁ = ι (𝔽[a, b] (2 * r + 1)) := by
      have := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hFn
      simpa only [map_mul, RatFunc.algebraMap_C, map_pow, map_natCast] using this
    have hQ₀' : algebraMap ℚ[X] (RatFunc ℚ) Q₀ = ι P - 1 := by
      dsimp only [Q₀]
      simp only [Polynomial.map_sub, Polynomial.map_one, map_sub, map_one]
    have hcoord : B * algebraMap ℚ[X] (RatFunc ℚ) P₀ =
        (a : RatFunc ℚ) * RatFunc.X * (B * algebraMap ℚ[X] (RatFunc ℚ) Q₀) +
          2 * (b : RatFunc ℚ) * (B * ι P) * q := by
      rw [hQ₀', hR]
      dsimp only [R]
      ring
    have hLodd : (ι (𝕃[a, b] (2 * r + 1)) : RatFunc ℚ) =
        (a : RatFunc ℚ) * RatFunc.X * ι (𝔽[a, b] (2 * r + 1)) +
          2 * (b : RatFunc ℚ) * ι (𝔽[a, b] (2 * r)) := by
      have h := congrArg (algebraMap ℚ[X] (RatFunc ℚ) ∘ Polynomial.map (Int.castRingHom ℚ))
        (lucasPoly_odd_eq a b r)
      simpa only [Function.comp_apply, iota_add, iota_mul, iota_C_nat, iota_X, iota_two] using h
    have hLadd : (ι (𝕃[a, b] (2 * r + 1)) : RatFunc ℚ) +
        (a : RatFunc ℚ) * RatFunc.X * ι (𝔽[a, b] (2 * r + 1)) =
        2 * ι (𝔽[a, b] (2 * r + 2)) := by
      have h := congrArg (algebraMap ℚ[X] (RatFunc ℚ) ∘ Polynomial.map (Int.castRingHom ℚ))
        (lucasPoly_odd_add_eq a b r)
      simpa only [Function.comp_apply, iota_add, iota_mul, iota_C_nat, iota_X, iota_two] using h
    have hF2r : (ι (𝔽[a, b] (2 * r)) : RatFunc ℚ) = ι (𝔽[a, b] r) * ι (𝕃[a, b] r) := by
      rw [fibPoly_two_mul, iota_mul]
    have hF2r2 : (ι (𝔽[a, b] (2 * r + 2)) : RatFunc ℚ) =
        ι (𝔽[a, b] (r + 1)) * ι (𝕃[a, b] (r + 1)) := by
      rw [show 2 * r + 2 = 2 * (r + 1) by omega, fibPoly_two_mul, iota_mul]
    have hFadd : (ι (𝔽[a, b] (2 * r + 1)) : RatFunc ℚ) + B =
        if Even r then ι (𝔽[a, b] (r + 1)) * ι (𝕃[a, b] r)
        else ι (𝔽[a, b] r) * ι (𝕃[a, b] (r + 1)) := by
      have h := fibPoly_two_mul_add_one_add a b r
      replace h := congrArg (fun x => (ι x : RatFunc ℚ)) h
      simp only [iota_add, iota_C_int, Int.cast_pow, Int.cast_natCast] at h
      split_ifs with he
      · rw [ite_eq_left he] at h; rw [h, iota_mul]
      · rw [ite_eq_right he] at h; rw [h, iota_mul]
    have hFsub : (ι (𝔽[a, b] (2 * r + 1)) : RatFunc ℚ) - B =
        if Even r then ι (𝔽[a, b] r) * ι (𝕃[a, b] (r + 1))
        else ι (𝔽[a, b] (r + 1)) * ι (𝕃[a, b] r) := by
      have h := fibPoly_two_mul_add_one_sub a b r
      replace h := congrArg (fun x => (ι x : RatFunc ℚ)) h
      simp only [iota_sub, iota_C_int, Int.cast_pow, Int.cast_natCast] at h
      split_ifs with he
      · rw [ite_eq_left he] at h; rw [h, iota_mul]
      · rw [ite_eq_right he] at h; rw [h, iota_mul]
    have hFr1 : (ι (𝔽[a, b] (r + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha r)
    have hLr : (ι (𝕃[a, b] r) : RatFunc ℚ) ≠ 0 := iota_ne_zero (lucas_ne_zero ha r)
    have hLr1 : (ι (𝕃[a, b] (r + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (lucas_ne_zero ha (r + 1))
    have h2_rf : (2 : RatFunc ℚ) ≠ 0 := two_ne_zero
    dsimp only [P₁, Q₁] at hLn' hFn'
    split_ifs at hLn' hFn' with hp hq_sign
    · -- Case (+1, +1)
      have hBPeq : B * ι P = ι (𝔽[a, b] (2 * r + 1)) + B := by
        rw [← hFn', hQ₀']; ring
      have hqeq : 2 * (b : RatFunc ℚ) * (B * ι P) * q =
          2 * (b : RatFunc ℚ) * ι (𝔽[a, b] (2 * r)) := by
        linear_combination -hcoord + hLn' - (a : RatFunc ℚ) * RatFunc.X * hFn' + hLodd
      rcases Nat.even_or_odd r with hr | hr
      · rw [ite_eq_left hr] at hFadd
        refine Or.inl ⟨r, Or.inl ?_⟩
        rw [hBPeq, hFadd, hF2r] at hqeq
        apply (eq_div_iff hFr1).mpr
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2_rf hb') hLr)
        linear_combination hqeq
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hr)] at hFadd
        have hFr : (ι (𝔽[a, b] r) : RatFunc ℚ) ≠ 0 := by
          intro h0
          apply hBP
          rw [hBPeq, hFadd, h0, zero_mul]
        refine Or.inl ⟨r, Or.inr (Or.inl ?_)⟩
        rw [hBPeq, hFadd, hF2r] at hqeq
        apply (eq_div_iff hLr1).mpr
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2_rf hb') hFr)
        linear_combination hqeq
    · -- Case (+1, -1)
      rw [map_neg, mul_neg] at hFn'
      have hBPeq : B * ι P = B - ι (𝔽[a, b] (2 * r + 1)) := by
        linear_combination -hFn' - B * hQ₀'
      have hqeq : 2 * (b : RatFunc ℚ) * (B * ι P) * q =
          2 * ι (𝔽[a, b] (2 * r + 2)) := by
        linear_combination -hcoord + hLn' + (a : RatFunc ℚ) * RatFunc.X * hFn' + hLadd
      rcases Nat.even_or_odd r with hr | hr
      · rw [ite_eq_left hr] at hFsub
        have hFr : (ι (𝔽[a, b] r) : RatFunc ℚ) ≠ 0 := by
          intro h0
          apply hBP
          have hsub0 : ι (𝔽[a, b] (2 * r + 1)) - B = 0 := by rw [hFsub, h0, zero_mul]
          linear_combination hBPeq - hsub0
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with hr0' | hpos
          · rw [hr0'] at hFr; simp at hFr
          · exact hpos
        refine Or.inr ⟨r, hr0, ?_⟩
        rw [show B * ι P = -(ι (𝔽[a, b] (2 * r + 1)) - B) by linear_combination hBPeq,
          hFsub, hF2r2] at hqeq
        apply (eq_div_iff (mul_ne_zero hb' hFr)).mpr
        apply mul_left_cancel₀ (mul_ne_zero h2_rf hLr1)
        linear_combination -hqeq
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hr)] at hFsub
        refine Or.inl ⟨r, Or.inr (Or.inr ?_)⟩
        rw [show B * ι P = -(ι (𝔽[a, b] (2 * r + 1)) - B) by linear_combination hBPeq,
          hFsub, hF2r2] at hqeq
        apply (eq_div_iff (mul_ne_zero hb' hLr)).mpr
        apply mul_left_cancel₀ (mul_ne_zero h2_rf hFr1)
        linear_combination -hqeq
    · -- Case (-1, +1)
      rw [map_neg, mul_neg] at hLn'
      have hBPeq : B * ι P = ι (𝔽[a, b] (2 * r + 1)) + B := by
        rw [← hFn', hQ₀']; ring
      have hqeq : 2 * (b : RatFunc ℚ) * (B * ι P) * q =
          -(2 * ι (𝔽[a, b] (2 * r + 2))) := by
        linear_combination -hcoord - hLn' - (a : RatFunc ℚ) * RatFunc.X * hFn' - hLadd
      rcases Nat.even_or_odd r with hr | hr
      · rw [ite_eq_left hr] at hFadd
        refine Or.inl ⟨r, Or.inr (Or.inr ?_)⟩
        rw [hBPeq, hFadd, hF2r2] at hqeq
        apply (eq_div_iff (mul_ne_zero hb' hLr)).mpr
        apply mul_left_cancel₀ (mul_ne_zero h2_rf hFr1)
        linear_combination hqeq
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hr)] at hFadd
        have hFr : (ι (𝔽[a, b] r) : RatFunc ℚ) ≠ 0 := by
          intro h0
          apply hBP
          rw [hBPeq, hFadd, h0, zero_mul]
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with hr0' | hpos
          · rw [hr0'] at hFr; simp at hFr
          · exact hpos
        refine Or.inr ⟨r, hr0, ?_⟩
        rw [hBPeq, hFadd, hF2r2] at hqeq
        apply (eq_div_iff (mul_ne_zero hb' hFr)).mpr
        apply mul_left_cancel₀ (mul_ne_zero h2_rf hLr1)
        linear_combination hqeq
    · -- Case (-1, -1)
      rw [map_neg, mul_neg] at hLn' hFn'
      have hBPeq : B * ι P = B - ι (𝔽[a, b] (2 * r + 1)) := by
        linear_combination -hFn' - B * hQ₀'
      have hqeq : 2 * (b : RatFunc ℚ) * (B * ι P) * q =
          -(2 * (b : RatFunc ℚ) * ι (𝔽[a, b] (2 * r))) := by
        linear_combination -hcoord - hLn' + (a : RatFunc ℚ) * RatFunc.X * hFn' - hLodd
      rcases Nat.even_or_odd r with hr | hr
      · rw [ite_eq_left hr] at hFsub
        have hFr : (ι (𝔽[a, b] r) : RatFunc ℚ) ≠ 0 := by
          intro h0
          apply hBP
          have hsub0 : ι (𝔽[a, b] (2 * r + 1)) - B = 0 := by rw [hFsub, h0, zero_mul]
          linear_combination hBPeq - hsub0
        refine Or.inl ⟨r, Or.inr (Or.inl ?_)⟩
        rw [show B * ι P = -(ι (𝔽[a, b] (2 * r + 1)) - B) by linear_combination hBPeq,
          hFsub, hF2r] at hqeq
        apply (eq_div_iff hLr1).mpr
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2_rf hb') hFr)
        linear_combination -hqeq
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hr)] at hFsub
        refine Or.inl ⟨r, Or.inl ?_⟩
        rw [show B * ι P = -(ι (𝔽[a, b] (2 * r + 1)) - B) by linear_combination hBPeq,
          hFsub, hF2r] at hqeq
        apply (eq_div_iff hFr1).mpr
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2_rf hb') hLr)
        linear_combination -hqeq
  · have fib_val (i : ℕ) :
        ∃ P : ℤ[X], (2 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1)))) /
            (1 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) -
              (b : RatFunc ℚ) * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) ^ 2) = ι P := by
      obtain ⟨P, hP⟩ := fibPoly_dvd_fib_mul_lucas hba i
      refine ⟨P, ?_⟩
      have hF₁ : (ι (𝔽[a, b] (i + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha i)
      have hden_id : 𝔽[a, b] (i + 1) ^ 2 - C (a : ℤ) * X * 𝔽[a, b] i * 𝔽[a, b] (i + 1) -
          C (b : ℤ) * 𝔽[a, b] i ^ 2 = C ((-(b : ℤ)) ^ i) := by
        have hc := fibPoly_cassini a b i
        have hr := generalizedFibonacciPolynomial_add_two
          (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) i
        linear_combination hc + 𝔽[a, b] i * hr
      have hnum_id : 2 * 𝔽[a, b] (i + 1) ^ 2 - C (a : ℤ) * X * 𝔽[a, b] i * 𝔽[a, b] (i + 1) =
          𝔽[a, b] (i + 1) * 𝕃[a, b] i := by
        have hL := lucasPoly_eq a b i
        linear_combination -𝔽[a, b] (i + 1) * hL
      have hden_ne : (ι (C ((-(b : ℤ)) ^ i)) : RatFunc ℚ) ≠ 0 :=
        iota_ne_zero (C_ne_zero.mpr (pow_ne_zero _
          (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hb.ne'))))
      have hdiv : (2 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1)))) /
          (1 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) -
            (b : RatFunc ℚ) * (ι (𝔽[a, b] i) / ι (𝔽[a, b] (i + 1))) ^ 2) =
          ι (𝔽[a, b] (i + 1) * 𝕃[a, b] i) / ι (C ((-(b : ℤ)) ^ i)) := by
        rw [← hden_id, ← hnum_id]
        simp only [iota_sub, iota_pow, iota_mul, iota_C_nat, iota_X, iota_two]
        field_simp [hF₁]
      rw [hdiv, div_eq_iff hden_ne, ← iota_mul, hP, mul_comm]
    have lucas_val (i : ℕ) :
        ∃ P : ℤ[X], (2 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1)))) /
            (1 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1))) -
              (b : RatFunc ℚ) * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1))) ^ 2) = ι P := by
      obtain ⟨P, hP⟩ := fibPoly_dvd_lucas_mul_fib hba i
      refine ⟨-P, ?_⟩
      have hL₁ : (ι (𝕃[a, b] (i + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (lucas_ne_zero ha (i + 1))
      let Δ : ℤ[X] := (C (a : ℤ) * X) ^ 2 + C (4 * (b : ℤ))
      have hΔ_ne : (ι Δ : RatFunc ℚ) ≠ 0 := by
        apply iota_ne_zero
        intro h0
        have he := congrArg (Polynomial.eval 1) h0
        simp only [Δ, eval_add, eval_pow, eval_mul, eval_C, eval_X, mul_one, eval_zero] at he
        have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
        have hb' : (0 : ℤ) < b := Int.natCast_pos.mpr hb
        nlinarith only [he, ha', hb']
      have hden_id : 𝕃[a, b] (i + 1) ^ 2 - C (a : ℤ) * X * 𝕃[a, b] i * 𝕃[a, b] (i + 1) -
          C (b : ℤ) * 𝕃[a, b] i ^ 2 = -Δ * C ((-(b : ℤ)) ^ i) := by
        have hc := lucasPoly_cassini a b i
        have hr := generalizedFibonacciPolynomial_add_two
          (2 : ℤ[X]) (C (a : ℤ) * X) (C (a : ℤ) * X) (C (b : ℤ)) i
        dsimp only [Δ]
        linear_combination hc + 𝕃[a, b] i * hr
      have hnum_id : 2 * 𝕃[a, b] (i + 1) ^ 2 - C (a : ℤ) * X * 𝕃[a, b] i * 𝕃[a, b] (i + 1) =
          Δ * (𝕃[a, b] (i + 1) * 𝔽[a, b] i) := by
        have hs := lucasPoly_succ a b i
        dsimp only [Δ]
        linear_combination 𝕃[a, b] (i + 1) * hs
      have hden_ne : (ι (C ((-(b : ℤ)) ^ i)) : RatFunc ℚ) ≠ 0 :=
        iota_ne_zero (C_ne_zero.mpr (pow_ne_zero _
          (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hb.ne'))))
      have hdiv : (2 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1)))) /
          (1 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1))) -
            (b : RatFunc ℚ) * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1))) ^ 2) =
          -ι (𝕃[a, b] (i + 1) * 𝔽[a, b] i) / ι (C ((-(b : ℤ)) ^ i)) := by
        have hLHS : (2 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1)))) /
            (1 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1))) -
              (b : RatFunc ℚ) * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1))) ^ 2) =
            (ι Δ * ι (𝕃[a, b] (i + 1) * 𝔽[a, b] i)) / (-(ι Δ * ι (C ((-(b : ℤ)) ^ i)))) := by
          have h1 := congrArg (fun x => (ι x : RatFunc ℚ)) hnum_id
          have h2 := congrArg (fun x => (ι x : RatFunc ℚ)) hden_id
          simp only [iota_sub, iota_pow, iota_mul, iota_neg, iota_C_nat, iota_X,
            iota_two] at h1 h2
          have hnum' : 2 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1))) =
              (ι Δ * ι (𝕃[a, b] (i + 1) * 𝔽[a, b] i)) / (ι (𝕃[a, b] (i + 1))) ^ 2 := by
            rw [iota_mul, ← h1]
            field_simp [hL₁]
          have hden' : 1 - (a : RatFunc ℚ) * RatFunc.X * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1))) -
              (b : RatFunc ℚ) * (ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1))) ^ 2 =
              -(ι Δ * ι (C ((-(b : ℤ)) ^ i))) / (ι (𝕃[a, b] (i + 1))) ^ 2 := by
            rw [← neg_mul, ← h2]
            field_simp [hL₁]
          rw [hnum', hden']
          field_simp [hL₁, hΔ_ne, hden_ne]
        rw [hLHS]
        field_simp [hΔ_ne, hden_ne]
      rw [hdiv, div_eq_iff hden_ne, iota_neg, neg_mul, ← iota_mul, mul_comm P, ← hP]
    rintro (⟨i, rfl | rfl | rfl⟩ | ⟨i, hi, rfl⟩)
    · exact fib_val i
    · exact lucas_val i
    · obtain ⟨P, hP⟩ := lucas_val i
      refine ⟨2 - P, ?_⟩
      let q' : RatFunc ℚ := ι (𝕃[a, b] i) / ι (𝕃[a, b] (i + 1))
      have hL₀ : (ι (𝕃[a, b] i) : RatFunc ℚ) ≠ 0 := iota_ne_zero (lucas_ne_zero ha i)
      have hL₁ : (ι (𝕃[a, b] (i + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (lucas_ne_zero ha (i + 1))
      have hq' : q' ≠ 0 := div_ne_zero hL₀ hL₁
      have href : -ι (𝕃[a, b] (i + 1)) / ((b : RatFunc ℚ) * ι (𝕃[a, b] i)) =
          -1 / ((b : RatFunc ℚ) * q') := by
        dsimp [q']
        field_simp [hb', hL₀, hL₁]
      rw [href, lucasPolyGenFun_reflect ha hb hq', hP, iota_sub, iota_two]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      obtain ⟨P, hP⟩ := fib_val (j + 1)
      refine ⟨2 - P, ?_⟩
      let q' : RatFunc ℚ := ι (𝔽[a, b] (j + 1)) / ι (𝔽[a, b] (j + 2))
      have hF₀ : (ι (𝔽[a, b] (j + 1)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha j)
      have hF₁ : (ι (𝔽[a, b] (j + 2)) : RatFunc ℚ) ≠ 0 := iota_ne_zero (fib_ne_zero ha (j + 1))
      have hq' : q' ≠ 0 := div_ne_zero hF₀ hF₁
      have href : -ι (𝔽[a, b] (j + 2)) / ((b : RatFunc ℚ) * ι (𝔽[a, b] (j + 1))) =
          -1 / ((b : RatFunc ℚ) * q') := by
        dsimp [q']
        field_simp [hb', hF₀, hF₁]
      rw [href, lucasPolyGenFun_reflect ha hb hq', hP, iota_sub, iota_two]

/-- **Integer values of the generalized Lucas generating function at rationals.** Let $a$ and $b$
be positive integers with $b \mid a$, and let $F_i(x), L_i(x) \in \mathbb{Z}[x]$ be the
polynomials with $F_0 = 0$, $F_1 = 1$, $L_0 = 2$, $L_1 = ax$ and
$G_{i+2} = ax\,G_{i+1} + b\,G_i$ for $G = F, L$ and all $i \ge 0$. For a rational number $q$, the
number $(2 - aq) / (1 - aq - bq^2)$ is an integer if and only if $q$ is one of
$F_i(1) / F_{i+1}(1)$, $L_i(1) / L_{i+1}(1)$ and $-L_{i+1}(1) / (b L_i(1))$ for some
$i \in \mathbb{N}$, or $q = -F_{i+1}(1) / (b F_i(1))$ for some $i \ge 1$.

Source: Yuji Tsuno, *Polynomial Values with Integer Coefficients for the Generating Functions of
Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024), Article tsuno05142024, Theorem 1.5
(`fq-2024-tsuno05142024-thm-1.5`). -/
public theorem lucasGenFun_eval_isInt_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ∣ a) (q : ℚ) :
    (∃ n : ℤ, (2 - a * q) / (1 - a * q - b * q ^ 2) = n) ↔
      (∃ i : ℕ, q = (((𝔽[a, b] i).eval 1 : ℤ) : ℚ) / (((𝔽[a, b] (i + 1)).eval 1 : ℤ) : ℚ) ∨
          q = (((𝕃[a, b] i).eval 1 : ℤ) : ℚ) / (((𝕃[a, b] (i + 1)).eval 1 : ℤ) : ℚ) ∨
          q = -(((𝕃[a, b] (i + 1)).eval 1 : ℤ) : ℚ) / (b * (((𝕃[a, b] i).eval 1 : ℤ) : ℚ))) ∨
        ∃ i : ℕ, 0 < i ∧
          q = -(((𝔽[a, b] (i + 1)).eval 1 : ℤ) : ℚ) / (b * (((𝔽[a, b] i).eval 1 : ℤ) : ℚ)) := by
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  let f : ℕ → ℚ := fun n => (((𝔽[a, b] n).eval 1 : ℤ) : ℚ)
  let l : ℕ → ℚ := fun n => (((𝕃[a, b] n).eval 1 : ℤ) : ℚ)
  constructor
  · rintro ⟨z, hz⟩
    have hD := evalGenFun_denom_ne_zero ha hb hba q
    have hzD : 2 - (a : ℚ) * q = (z : ℚ) * (1 - a * q - b * q ^ 2) := (div_eq_iff hD).mp hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [Int.cast_zero, zero_mul, sub_eq_zero] at hzD
      have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      refine Or.inl ⟨0, Or.inr (Or.inl ?_)⟩
      change q = l 0 / l 1
      have hl0 : l 0 = 2 := by simp [l]
      have hl1 : l 1 = a := by simp [l]
      rw [hl0, hl1]
      exact (eq_div_iff ha').mpr (by linear_combination -hzD)
    let p : ℚ := (a : ℚ) * (z - 1) + 2 * b * z * q
    let Q_int : ℤ := z - 1
    let k : ℤ := (a ^ 2 + 4 * (b : ℤ)) * Q_int ^ 2 - 4 * b
    have hp₂ : p ^ 2 = (k : ℚ) := by
      dsimp only [p, k, Q_int]
      push_cast
      linear_combination 4 * (b : ℚ) * z * hzD
    have hden : p.den = 1 := by
      have h := congrArg Rat.den hp₂
      rw [Rat.den_pow, Rat.den_intCast] at h
      exact (Nat.pow_eq_one.mp h).resolve_right (by decide)
    have hpnum : (p.num : ℚ) = p := Rat.intCast_num_of_den_eq_one hden
    let P_int : ℤ := p.num
    have hpell_int : P_int ^ 2 - (a ^ 2 + 4 * (b : ℤ)) * Q_int ^ 2 = -4 * b := by
      apply (Int.cast_injective (α := ℚ))
      push_cast
      change (P_int : ℚ) ^ 2 - _ = _
      rw [hpnum, hp₂]
      dsimp only [k]
      push_cast
      ring
    let P : ℕ := P_int.natAbs
    let Q : ℕ := Q_int.natAbs
    have hpell : (P : ℤ) ^ 2 - (a ^ 2 + 4 * b) * Q ^ 2 = -4 * b := by
      simpa only [P, Q, Int.natAbs_sq] using hpell_int
    obtain ⟨r, hL, hF⟩ := fibLucas_odd_of_pell_eq ha hb hba hpell
    let B : ℚ := (b : ℚ) ^ r
    have hB : B ≠ 0 := pow_ne_zero r hb'
    have hBz : B * (z : ℚ) ≠ 0 := mul_ne_zero hB (Int.cast_ne_zero.mpr hz0)
    have hcoord : B * (P_int : ℚ) =
        (a : ℚ) * (B * (Q_int : ℚ)) + 2 * b * (B * z) * q := by
      have hp' : (P_int : ℚ) = p := hpnum
      rw [hp']
      dsimp only [p, Q_int]
      push_cast
      ring
    have hLodd : l (2 * r + 1) = a * f (2 * r + 1) + 2 * b * f (2 * r) := by
      have h := congrArg (Polynomial.eval 1) (lucasPoly_odd_eq a b r)
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_one, eval_ofNat] at h
      dsimp only [f, l]
      have hq := congrArg (Int.cast (R := ℚ)) h
      push_cast at hq
      exact hq
    have hLadd : l (2 * r + 1) + a * f (2 * r + 1) = 2 * f (2 * r + 2) := by
      have h := congrArg (Polynomial.eval 1) (lucasPoly_odd_add_eq a b r)
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_one, eval_ofNat] at h
      dsimp only [f, l]
      have hq := congrArg (Int.cast (R := ℚ)) h
      push_cast at hq
      exact hq
    have hf2r : f (2 * r) = f r * l r := by
      have h := congrArg (Polynomial.eval 1) (fibPoly_two_mul a b r)
      rw [eval_mul] at h
      dsimp only [f, l]
      have hq := congrArg (Int.cast (R := ℚ)) h
      push_cast at hq
      exact hq
    have hf2r2 : f (2 * r + 2) = f (r + 1) * l (r + 1) := by
      have h := congrArg (Polynomial.eval 1) (fibPoly_two_mul a b (r + 1))
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, eval_mul] at h
      dsimp only [f, l]
      have hq := congrArg (Int.cast (R := ℚ)) h
      push_cast at hq
      exact hq
    have hfadd : f (2 * r + 1) + B =
        if Even r then f (r + 1) * l r else f r * l (r + 1) := by
      have h := congrArg (Polynomial.eval 1) (fibPoly_two_mul_add_one_add a b r)
      dsimp only [f, l, B]
      split_ifs with he
      · rw [ite_eq_left he] at h
        simp only [eval_add, eval_mul, eval_C] at h
        have hq := congrArg (Int.cast (R := ℚ)) h
        push_cast at hq
        exact hq
      · rw [ite_eq_right he] at h
        simp only [eval_add, eval_mul, eval_C] at h
        have hq := congrArg (Int.cast (R := ℚ)) h
        push_cast at hq
        exact hq
    have hfsub : f (2 * r + 1) - B =
        if Even r then f r * l (r + 1) else f (r + 1) * l r := by
      have h := congrArg (Polynomial.eval 1) (fibPoly_two_mul_add_one_sub a b r)
      dsimp only [f, l, B]
      split_ifs with he
      · rw [ite_eq_left he] at h
        simp only [eval_sub, eval_mul, eval_C] at h
        have hq := congrArg (Int.cast (R := ℚ)) h
        push_cast at hq
        exact hq
      · rw [ite_eq_right he] at h
        simp only [eval_sub, eval_mul, eval_C] at h
        have hq := congrArg (Int.cast (R := ℚ)) h
        push_cast at hq
        exact hq
    have hfr1 : f (r + 1) ≠ 0 := Int.cast_ne_zero.mpr (fib_eval_one_pos (b := b) ha r).ne'
    have hlr : l r ≠ 0 := Int.cast_ne_zero.mpr (lucas_eval_one_pos (b := b) ha r).ne'
    have hlr1 : l (r + 1) ≠ 0 := Int.cast_ne_zero.mpr (lucas_eval_one_pos (b := b) ha (r + 1)).ne'
    have hLq : B * (P : ℚ) = l (2 * r + 1) := by
      dsimp only [B, l]
      have hq := congrArg (Int.cast (R := ℚ)) hL
      push_cast at hq
      exact hq
    have hFq : B * (Q : ℚ) = f (2 * r + 1) := by
      dsimp only [B, f]
      have hq := congrArg (Int.cast (R := ℚ)) hF
      push_cast at hq
      exact hq
    have h2_q : (2 : ℚ) ≠ 0 := two_ne_zero
    rcases Int.natAbs_eq P_int with hP_eq | hP_eq <;>
      rcases Int.natAbs_eq Q_int with hQ_eq | hQ_eq
    · -- Case (+1, +1)
      have hBP : B * (P_int : ℚ) = l (2 * r + 1) := by rw [hP_eq]; exact hLq
      have hBQ : B * (Q_int : ℚ) = f (2 * r + 1) := by rw [hQ_eq]; exact hFq
      have hBzeq : B * (z : ℚ) = f (2 * r + 1) + B := by
        rw [← hBQ]
        dsimp only [Q_int]
        push_cast
        ring
      have hqeq : 2 * (b : ℚ) * (B * z) * q = 2 * (b : ℚ) * f (2 * r) := by
        linear_combination -hcoord + hBP - (a : ℚ) * hBQ + hLodd
      rcases Nat.even_or_odd r with hr | hr
      · rw [ite_eq_left hr] at hfadd
        refine Or.inl ⟨r, Or.inl ?_⟩
        rw [hBzeq, hfadd, hf2r] at hqeq
        apply (eq_div_iff hfr1).mpr
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2_q hb') hlr)
        linear_combination hqeq
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hr)] at hfadd
        have hfr : f r ≠ 0 := by
          intro h0
          apply hBz
          rw [hBzeq, hfadd, h0, zero_mul]
        refine Or.inl ⟨r, Or.inr (Or.inl ?_)⟩
        rw [hBzeq, hfadd, hf2r] at hqeq
        apply (eq_div_iff hlr1).mpr
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2_q hb') hfr)
        linear_combination hqeq
    · -- Case (+1, -1)
      have hBP : B * (P_int : ℚ) = l (2 * r + 1) := by rw [hP_eq]; exact hLq
      have hBQ : B * (Q_int : ℚ) = -f (2 * r + 1) := by
        rw [hQ_eq, Int.cast_neg, Int.cast_natCast, mul_neg, hFq]
      have hBzeq : B * (z : ℚ) = -(f (2 * r + 1) - B) := by
        have h' : B * (Q_int : ℚ) = B * (z : ℚ) - B := by
          dsimp only [Q_int]; push_cast; ring
        linear_combination hBQ - h'
      have hqeq : 2 * (b : ℚ) * (B * z) * q = 2 * f (2 * r + 2) := by
        linear_combination -hcoord + hBP - (a : ℚ) * hBQ + hLadd
      rcases Nat.even_or_odd r with hr | hr
      · rw [ite_eq_left hr] at hfsub
        have hfr : f r ≠ 0 := by
          intro h0
          apply hBz
          rw [hBzeq, hfsub, h0, zero_mul, neg_zero]
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | hpos
          · simp [f] at hfr
          · exact hpos
        refine Or.inr ⟨r, hr0, ?_⟩
        rw [hBzeq, hfsub, hf2r2] at hqeq
        apply (eq_div_iff (mul_ne_zero hb' hfr)).mpr
        apply mul_left_cancel₀ (mul_ne_zero h2_q hlr1)
        linear_combination -hqeq
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hr)] at hfsub
        refine Or.inl ⟨r, Or.inr (Or.inr ?_)⟩
        rw [hBzeq, hfsub, hf2r2] at hqeq
        apply (eq_div_iff (mul_ne_zero hb' hlr)).mpr
        apply mul_left_cancel₀ (mul_ne_zero h2_q hfr1)
        linear_combination -hqeq
    · -- Case (-1, +1)
      have hBP : B * (P_int : ℚ) = -l (2 * r + 1) := by
        rw [hP_eq, Int.cast_neg, Int.cast_natCast, mul_neg, hLq]
      have hBQ : B * (Q_int : ℚ) = f (2 * r + 1) := by rw [hQ_eq]; exact hFq
      have hBzeq : B * (z : ℚ) = f (2 * r + 1) + B := by
        rw [← hBQ]; dsimp only [Q_int]; push_cast; ring
      have hqeq : 2 * (b : ℚ) * (B * z) * q = -(2 * f (2 * r + 2)) := by
        linear_combination -hcoord + hBP - (a : ℚ) * hBQ - hLadd
      rcases Nat.even_or_odd r with hr | hr
      · rw [ite_eq_left hr] at hfadd
        refine Or.inl ⟨r, Or.inr (Or.inr ?_)⟩
        rw [hBzeq, hfadd, hf2r2] at hqeq
        apply (eq_div_iff (mul_ne_zero hb' hlr)).mpr
        apply mul_left_cancel₀ (mul_ne_zero h2_q hfr1)
        linear_combination hqeq
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hr)] at hfadd
        have hfr : f r ≠ 0 := by
          intro h0
          apply hBz
          rw [hBzeq, hfadd, h0, zero_mul]
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | hpos
          · simp [f] at hfr
          · exact hpos
        refine Or.inr ⟨r, hr0, ?_⟩
        rw [hBzeq, hfadd, hf2r2] at hqeq
        apply (eq_div_iff (mul_ne_zero hb' hfr)).mpr
        apply mul_left_cancel₀ (mul_ne_zero h2_q hlr1)
        linear_combination hqeq
    · -- Case (-1, -1)
      have hBP : B * (P_int : ℚ) = -l (2 * r + 1) := by
        rw [hP_eq, Int.cast_neg, Int.cast_natCast, mul_neg, hLq]
      have hBQ : B * (Q_int : ℚ) = -f (2 * r + 1) := by
        rw [hQ_eq, Int.cast_neg, Int.cast_natCast, mul_neg, hFq]
      have hBzeq : B * (z : ℚ) = -(f (2 * r + 1) - B) := by
        have h' : B * (Q_int : ℚ) = B * (z : ℚ) - B := by
          dsimp only [Q_int]; push_cast; ring
        linear_combination hBQ - h'
      have hqeq : 2 * (b : ℚ) * (B * z) * q = -(2 * (b : ℚ) * f (2 * r)) := by
        linear_combination -hcoord + hBP - (a : ℚ) * hBQ - hLodd
      rcases Nat.even_or_odd r with hr | hr
      · rw [ite_eq_left hr] at hfsub
        have hfr : f r ≠ 0 := by
          intro h0
          apply hBz
          rw [hBzeq, hfsub, h0, zero_mul, neg_zero]
        refine Or.inl ⟨r, Or.inr (Or.inl ?_)⟩
        rw [hBzeq, hfsub, hf2r] at hqeq
        apply (eq_div_iff hlr1).mpr
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2_q hb') hfr)
        linear_combination -hqeq
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hr)] at hfsub
        refine Or.inl ⟨r, Or.inl ?_⟩
        rw [hBzeq, hfsub, hf2r] at hqeq
        apply (eq_div_iff hfr1).mpr
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2_q hb') hlr)
        linear_combination -hqeq
  · have fib_val (i : ℕ) :
        ∃ n : ℤ, (2 - (a : ℚ) * (f i / f (i + 1))) /
            (1 - a * (f i / f (i + 1)) - b * (f i / f (i + 1)) ^ 2) = n := by
      have hdiv_int : (-(b : ℤ)) ^ i ∣ (𝔽[a, b] (i + 1)).eval 1 * (𝕃[a, b] i).eval 1 := by
        have h := map_dvd (evalRingHom (1 : ℤ)) (fibPoly_dvd_fib_mul_lucas hba i)
        simpa only [coe_evalRingHom, eval_C, eval_mul] using h
      obtain ⟨n, hn⟩ := hdiv_int
      refine ⟨n, ?_⟩
      have hF₁ : f (i + 1) ≠ 0 := Int.cast_ne_zero.mpr (fib_eval_one_pos (b := b) ha i).ne'
      have hden_id : f (i + 1) ^ 2 - (a : ℚ) * f i * f (i + 1) - b * f i ^ 2 =
          (-(b : ℚ)) ^ i := by
        have hc := congrArg (Polynomial.eval 1) (fibPoly_cassini a b i)
        have hr := congrArg (Polynomial.eval 1) (generalizedFibonacciPolynomial_add_two
          (0 : ℤ[X]) 1 (C (a : ℤ) * X) (C (b : ℤ)) i)
        simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X, mul_one] at hc hr
        have hid : (𝔽[a, b] (i + 1)).eval 1 ^ 2 - (a : ℤ) * (𝔽[a, b] i).eval 1 *
            (𝔽[a, b] (i + 1)).eval 1 - b * (𝔽[a, b] i).eval 1 ^ 2 = (-(b : ℤ)) ^ i := by
          linear_combination hc + (𝔽[a, b] i).eval 1 * hr
        dsimp only [f]
        have hq := congrArg (Int.cast (R := ℚ)) hid
        push_cast at hq
        exact hq
      have hnum_id : 2 * f (i + 1) ^ 2 - (a : ℚ) * f i * f (i + 1) = f (i + 1) * l i := by
        have hL := congrArg (Polynomial.eval 1) (lucasPoly_eq a b i)
        simp only [eval_sub, eval_mul, eval_ofNat, eval_C, eval_X, mul_one] at hL
        have hid : 2 * (𝔽[a, b] (i + 1)).eval 1 ^ 2 - (a : ℤ) * (𝔽[a, b] i).eval 1 *
            (𝔽[a, b] (i + 1)).eval 1 = (𝔽[a, b] (i + 1)).eval 1 * (𝕃[a, b] i).eval 1 := by
          linear_combination -(𝔽[a, b] (i + 1)).eval 1 * hL
        dsimp only [f, l]
        have hq := congrArg (Int.cast (R := ℚ)) hid
        push_cast at hq
        exact hq
      have hden_ne : (-(b : ℚ)) ^ i ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb')
      have hnq : f (i + 1) * l i = (-(b : ℚ)) ^ i * n := by
        dsimp only [f, l]
        have hq := congrArg (Int.cast (R := ℚ)) hn
        push_cast at hq
        exact hq
      have hdiv : (2 - (a : ℚ) * (f i / f (i + 1))) /
          (1 - a * (f i / f (i + 1)) - b * (f i / f (i + 1)) ^ 2) =
          (f (i + 1) * l i) / (-(b : ℚ)) ^ i := by
        rw [← hden_id, ← hnum_id]
        field_simp [hF₁]
      rw [hdiv, div_eq_iff hden_ne, hnq, mul_comm]
    have lucas_val (i : ℕ) :
        ∃ n : ℤ, (2 - (a : ℚ) * (l i / l (i + 1))) /
            (1 - a * (l i / l (i + 1)) - b * (l i / l (i + 1)) ^ 2) = n := by
      have hdiv_int : (-(b : ℤ)) ^ i ∣ (𝕃[a, b] (i + 1)).eval 1 * (𝔽[a, b] i).eval 1 := by
        have h := map_dvd (evalRingHom (1 : ℤ)) (fibPoly_dvd_lucas_mul_fib hba i)
        simpa only [coe_evalRingHom, eval_C, eval_mul] using h
      obtain ⟨n, hn⟩ := hdiv_int
      refine ⟨-n, ?_⟩
      have hL₁ : l (i + 1) ≠ 0 := Int.cast_ne_zero.mpr (lucas_eval_one_pos (b := b) ha (i + 1)).ne'
      let Δ : ℚ := (a : ℚ) ^ 2 + 4 * b
      have hΔ : Δ ≠ 0 := by positivity
      have hden_id : l (i + 1) ^ 2 - (a : ℚ) * l i * l (i + 1) - b * l i ^ 2 =
          -Δ * (-(b : ℚ)) ^ i := by
        have hc := congrArg (Polynomial.eval 1) (lucasPoly_cassini a b i)
        have hr := congrArg (Polynomial.eval 1) (generalizedFibonacciPolynomial_add_two
          (2 : ℤ[X]) (C (a : ℤ) * X) (C (a : ℤ) * X) (C (b : ℤ)) i)
        simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_neg, eval_C, eval_X,
          mul_one] at hc hr
        have hid : (𝕃[a, b] (i + 1)).eval 1 ^ 2 - (a : ℤ) * (𝕃[a, b] i).eval 1 *
            (𝕃[a, b] (i + 1)).eval 1 - b * (𝕃[a, b] i).eval 1 ^ 2 =
            -((a : ℤ) ^ 2 + 4 * b) * (-(b : ℤ)) ^ i := by
          linear_combination hc + (𝕃[a, b] i).eval 1 * hr
        dsimp only [l, Δ]
        have hq := congrArg (Int.cast (R := ℚ)) hid
        push_cast at hq
        exact hq
      have hnum_id : 2 * l (i + 1) ^ 2 - (a : ℚ) * l i * l (i + 1) = Δ * (l (i + 1) * f i) := by
        have hs := congrArg (Polynomial.eval 1) (lucasPoly_succ a b i)
        simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_ofNat, eval_C, eval_X,
          mul_one] at hs
        have hid : 2 * (𝕃[a, b] (i + 1)).eval 1 ^ 2 - (a : ℤ) * (𝕃[a, b] i).eval 1 *
            (𝕃[a, b] (i + 1)).eval 1 = ((a : ℤ) ^ 2 + 4 * b) *
              ((𝕃[a, b] (i + 1)).eval 1 * (𝔽[a, b] i).eval 1) := by
          linear_combination (𝕃[a, b] (i + 1)).eval 1 * hs
        dsimp only [f, l, Δ]
        have hq := congrArg (Int.cast (R := ℚ)) hid
        push_cast at hq
        exact hq
      have hden_ne : (-(b : ℚ)) ^ i ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb')
      have hnq : l (i + 1) * f i = (-(b : ℚ)) ^ i * n := by
        dsimp only [f, l]
        have hq := congrArg (Int.cast (R := ℚ)) hn
        push_cast at hq
        exact hq
      have hLHS : (2 - (a : ℚ) * (l i / l (i + 1))) /
          (1 - a * (l i / l (i + 1)) - b * (l i / l (i + 1)) ^ 2) =
          (Δ * (l (i + 1) * f i)) / (-(Δ * (-(b : ℚ)) ^ i)) := by
        have hden' : l (i + 1) ^ 2 - (a : ℚ) * l i * l (i + 1) - b * l i ^ 2 =
            -(Δ * (-(b : ℚ)) ^ i) := by rw [hden_id]; ring
        rw [← hden', ← hnum_id]
        field_simp [hL₁]
      rw [hLHS, show (Δ * (l (i + 1) * f i)) / (-(Δ * (-(b : ℚ)) ^ i)) =
        -(l (i + 1) * f i) / (-(b : ℚ)) ^ i by field_simp [hΔ, hden_ne]]
      rw [div_eq_iff hden_ne, hnq]
      push_cast
      ring
    rintro (⟨i, rfl | rfl | rfl⟩ | ⟨i, hi, rfl⟩)
    · exact fib_val i
    · exact lucas_val i
    · obtain ⟨n, hn⟩ := lucas_val i
      refine ⟨2 - n, ?_⟩
      let q' : ℚ := l i / l (i + 1)
      have hL₀ : l i ≠ 0 := Int.cast_ne_zero.mpr (lucas_eval_one_pos (b := b) ha i).ne'
      have hL₁ : l (i + 1) ≠ 0 := Int.cast_ne_zero.mpr (lucas_eval_one_pos (b := b) ha (i + 1)).ne'
      have hq' : q' ≠ 0 := div_ne_zero hL₀ hL₁
      have href : -l (i + 1) / (b * l i) = -1 / (b * q') := by
        dsimp [q']
        field_simp [hb', hL₀, hL₁]
      change (2 - (a : ℚ) * (-l (i + 1) / (b * l i))) /
        (1 - a * (-l (i + 1) / (b * l i)) - b * (-l (i + 1) / (b * l i)) ^ 2) = ↑(2 - n)
      rw [href, evalGenFun_reflect ha hb hba hq', hn]
      push_cast
      rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      obtain ⟨n, hn⟩ := fib_val (j + 1)
      refine ⟨2 - n, ?_⟩
      let q' : ℚ := f (j + 1) / f (j + 2)
      have hF₀ : f (j + 1) ≠ 0 := Int.cast_ne_zero.mpr (fib_eval_one_pos (b := b) ha j).ne'
      have hF₁ : f (j + 2) ≠ 0 := Int.cast_ne_zero.mpr (fib_eval_one_pos (b := b) ha (j + 1)).ne'
      have hq' : q' ≠ 0 := div_ne_zero hF₀ hF₁
      have href : -f (j + 2) / (b * f (j + 1)) = -1 / (b * q') := by
        dsimp [q']
        field_simp [hb', hF₀, hF₁]
      change (2 - (a : ℚ) * (-f (j + 2) / (b * f (j + 1)))) /
        (1 - a * (-f (j + 2) / (b * f (j + 1))) - b * (-f (j + 2) / (b * f (j + 1))) ^ 2) =
        ↑(2 - n)
      rw [href, evalGenFun_reflect ha hb hba hq', hn]
      push_cast
      rfl

end

end MetaMathlibExt
