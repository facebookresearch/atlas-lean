/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Basic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Mertens

/-!
# Sums of multiplicative functions over squarefree numbers: tails and moments

* `sum_le_prod_one_add`: a nonnegative multiplicative function `F` supported on squarefree
  numbers has `∑_{s ∈ S} F s ≤ ∏_{p ∈ P} (1 + F p)` whenever the prime factors of every `s ∈ S`
  lie in `P` (and `≤ ∏ - 1` when moreover `1 ∉ S`).
* `sum_moebius_sq_div_totient_sq_le_of_lt`: `∑_{s ∈ S} μ(s)² / φ(s)² ≤ 4 e⁴ / D` when every
  `s ∈ S` is at least `2` and has all its prime factors above `D ≥ 1`.
* `sum_moebius_sq_div_totient_sq_le`: `∑_{s ∈ S} μ(s)² / φ(s)² ≤ e²` for every finite `S`.
* `exists_sum_moebius_sq_mul_card_divisors_pow_div_totient_le_log_pow`: for every `c`,
  `∑_{q ≤ x} μ(q)² d(q) ^ c / φ(q) ≤ C (log x) ^ C` for `x ≥ 3`.

## References

* J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), arXiv:1311.4600, Section 6.
* H. Halberstam and H.-E. Richert, *Sieve Methods*, Academic Press (1974), Chapter 5.
-/

@[expose] public section

open Finset ArithmeticFunction

namespace MathlibExt.NumberTheory.MaynardSieve

private theorem sum_le_sum_divisors_prod {F : ArithmeticFunction ℝ} (hF0 : ∀ n, 0 ≤ F n)
    (hsq : ∀ n, ¬ Squarefree n → F n = 0) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {S : Finset ℕ} (hS : ∀ s ∈ S, s.primeFactors ⊆ P) (T : Finset ℕ)
    (hT : ∀ s ∈ S, Squarefree s → s ∈ (∏ p ∈ P, p).divisors → s ∈ T) :
    ∑ s ∈ S, F s ≤ ∑ d ∈ T, F d := by
  have hprod : ∏ p ∈ P, p ≠ 0 := prod_ne_zero_iff.mpr fun p hp ↦ (hP p hp).ne_zero
  calc ∑ s ∈ S, F s = ∑ s ∈ S.filter Squarefree, F s := by
        rw [sum_filter]
        exact sum_congr rfl fun s _ ↦ by split_ifs with h <;> simp [hsq s, h]
    _ ≤ ∑ d ∈ T, F d := by
        refine sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun d _ _ ↦ hF0 d
        obtain ⟨hsS, hssq⟩ := mem_filter.mp hs
        exact hT s hsS hssq (Nat.mem_divisors.mpr ⟨dvd_prod_of_squarefree hssq (hS s hsS), hprod⟩)

/-- **Euler product bound.** If `F` is multiplicative, nonnegative and supported on
squarefree numbers, and the prime factors of every `s ∈ S` lie in a finite set `P` of primes, then
`∑_{s ∈ S} F s ≤ ∏_{p ∈ P} (1 + F p)`. -/
theorem sum_le_prod_one_add {F : ArithmeticFunction ℝ} (hF : F.IsMultiplicative)
    (hF0 : ∀ n, 0 ≤ F n) (hsq : ∀ n, ¬ Squarefree n → F n = 0) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {S : Finset ℕ} (hS : ∀ s ∈ S, s.primeFactors ⊆ P) :
    ∑ s ∈ S, F s ≤ ∏ p ∈ P, (1 + F p) := by
  refine (sum_le_sum_divisors_prod hF0 hsq hP hS _ (fun s _ _ hs ↦ hs)).trans
    (le_of_eq ?_)
  have := sum_divisors_prod_pow hF P hP 1
  simp only [pow_one, sum_range_succ, range_one, sum_singleton, pow_zero, hF.map_one] at this
  exact this

/-- The version of `sum_le_prod_one_add` for sets `S` not containing `1`:
`∑_{s ∈ S} F s ≤ ∏_{p ∈ P} (1 + F p) - 1`. -/
theorem sum_le_prod_one_add_sub_one {F : ArithmeticFunction ℝ} (hF : F.IsMultiplicative)
    (hF0 : ∀ n, 0 ≤ F n) (hsq : ∀ n, ¬ Squarefree n → F n = 0) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {S : Finset ℕ} (hS : ∀ s ∈ S, s.primeFactors ⊆ P)
    (h1 : 1 ∉ S) : ∑ s ∈ S, F s ≤ ∏ p ∈ P, (1 + F p) - 1 := by
  have hprod : ∏ p ∈ P, p ≠ 0 := prod_ne_zero_iff.mpr fun p hp ↦ (hP p hp).ne_zero
  have h1mem : 1 ∈ (∏ p ∈ P, p).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hprod⟩
  refine (sum_le_sum_divisors_prod hF0 hsq hP hS ((∏ p ∈ P, p).divisors.erase 1)
    (fun s hsS _ hs ↦ mem_erase.mpr ⟨fun h ↦ h1 (h ▸ hsS), hs⟩)).trans
    (le_of_eq ?_)
  rw [sum_erase_eq_sub h1mem, hF.map_one]
  have := sum_divisors_prod_pow hF P hP 1
  simp only [pow_one, sum_range_succ, range_one, sum_singleton, pow_zero, hF.map_one] at this
  rw [this]

/-- The weight `s ↦ μ(s)² / φ(s)²`. -/
private noncomputable def moebiusSqDivTotientSq : ArithmeticFunction ℝ :=
  ⟨fun s ↦ if Squarefree s then 1 / (s.totient : ℝ) ^ 2 else 0, by simp⟩

/-- Unfolding `moebiusSqDivTotientSq`. -/
private theorem moebiusSqDivTotientSq_apply (s : ℕ) : moebiusSqDivTotientSq s =
    if Squarefree s then 1 / (s.totient : ℝ) ^ 2 else 0 := rfl

/-- `μ(s)² / φ(s)² = moebiusSqDivTotientSq s`. -/
private theorem moebius_sq_div_totient_sq_eq (s : ℕ) :
    ((moebius s : ℤ) : ℝ) ^ 2 / (s.totient : ℝ) ^ 2 = moebiusSqDivTotientSq s := by
  rw [moebiusSqDivTotientSq_apply]
  by_cases hs : Squarefree s
  · have : ((moebius s : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    rw [ite_eq_left hs, this]
  · rw [ite_eq_right hs, moebius_eq_zero_of_not_squarefree hs]
    simp

/-- `s ↦ μ(s)² / φ(s)²` is multiplicative. -/
private theorem isMultiplicative_moebiusSqDivTotientSq :
    moebiusSqDivTotientSq.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [moebiusSqDivTotientSq_apply], ?_⟩
  intro m n _ _ hmn
  by_cases h1 : Squarefree m
  · by_cases h2 : Squarefree n
    · rw [moebiusSqDivTotientSq_apply, moebiusSqDivTotientSq_apply,
        moebiusSqDivTotientSq_apply, ite_eq_left ((Nat.squarefree_mul hmn).mpr ⟨h1, h2⟩),
        ite_eq_left h1, ite_eq_left h2, Nat.totient_mul hmn]
      push_cast
      field_simp
    · rw [moebiusSqDivTotientSq_apply (m * n), moebiusSqDivTotientSq_apply n,
        ite_eq_right fun h ↦ h2 ((Nat.squarefree_mul hmn).mp h).2, ite_eq_right h2, mul_zero]
  · rw [moebiusSqDivTotientSq_apply (m * n), moebiusSqDivTotientSq_apply m,
      ite_eq_right fun h ↦ h1 ((Nat.squarefree_mul hmn).mp h).1, ite_eq_right h1, zero_mul]

private theorem moebiusSqDivTotientSq_nonneg (n : ℕ) : 0 ≤ moebiusSqDivTotientSq n := by
  rw [moebiusSqDivTotientSq_apply]
  split_ifs <;> positivity

private theorem moebiusSqDivTotientSq_prime {p : ℕ} (hp : p.Prime) :
    moebiusSqDivTotientSq p = 1 / ((p : ℝ) - 1) ^ 2 := by
  rw [moebiusSqDivTotientSq_apply, ite_eq_left hp.prime.squarefree, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one]

private theorem one_div_sub_one_sq_le {p : ℕ} (hp : p.Prime) :
    1 / ((p : ℝ) - 1) ^ 2 ≤ 2 * (1 / ((p : ℝ) * (p - 1))) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (0 : ℝ) < p - 1 := by linarith
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem exp_sub_one_le {t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    Real.exp t - 1 ≤ t * Real.exp 4 := by
  have h := Real.add_one_le_exp (-t)
  have hmul : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp t - 1 ≤ t * Real.exp t := by
    have := mul_le_mul_of_nonneg_right h (Real.exp_pos t).le
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht4) ht)

/-- **Tail of `∑ μ² / φ²`.** If `D ≥ 1` and every `s ∈ S` satisfies `s ≥ 2` and has all its prime
factors greater than `D`, then `∑_{s ∈ S} μ(s)² / φ(s)² ≤ 4 e⁴ / D`. -/
theorem sum_moebius_sq_div_totient_sq_le_of_lt {D : ℝ} (hD : 1 ≤ D) {S : Finset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ ∀ p ∈ s.primeFactors, D < p) :
    ∑ s ∈ S, ((moebius s : ℤ) : ℝ) ^ 2 / (s.totient : ℝ) ^ 2 ≤ 4 * Real.exp 4 / D := by
  simp_rw [moebius_sq_div_totient_sq_eq]
  set B := S.sup id
  set P := (Nat.primesLE B).filter (fun p : ℕ ↦ D < p)
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hSP : ∀ s ∈ S, s.primeFactors ⊆ P := by
    intro s hs p hp
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans ?_,
      Nat.prime_of_mem_primeFactors hp⟩, (hS s hs).2 p hp⟩
    exact le_sup (f := id) hs
  have h1 : 1 ∉ S := fun h ↦ by have := (hS 1 h).1; omega
  have hmain := sum_le_prod_one_add_sub_one isMultiplicative_moebiusSqDivTotientSq
    moebiusSqDivTotientSq_nonneg (fun n hn ↦ by simp [moebiusSqDivTotientSq_apply, hn]) hP hSP h1
  have hDf : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsum : ∑ p ∈ P, moebiusSqDivTotientSq p ≤ 4 / D := by
    calc ∑ p ∈ P, moebiusSqDivTotientSq p ≤ ∑ p ∈ P, 2 * (1 / ((p : ℝ) * (p - 1))) :=
          sum_le_sum fun p hp ↦ by
            rw [moebiusSqDivTotientSq_prime (hP p hp)]
            exact one_div_sub_one_sq_le (hP p hp)
      _ ≤ ∑ n ∈ Ioc ⌊D⌋₊ B, 2 * (1 / ((n : ℝ) * (n - 1))) := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun n hn _ ↦ ?_
          · obtain ⟨hpB, hpD⟩ := mem_filter.mp hp
            exact mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hpD,
              (Nat.mem_primesLE.mp hpB).1⟩
          · have : (1 : ℝ) < n := by
              have := (mem_Ioc.mp hn).1
              exact_mod_cast (show 1 < n by omega)
            have : (0 : ℝ) < n - 1 := by linarith
            positivity
      _ = 2 * ∑ n ∈ Ioc ⌊D⌋₊ B, 1 / ((n : ℝ) * (n - 1)) := (mul_sum _ _ _).symm
      _ ≤ 2 * (1 / ⌊D⌋₊) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_one_div_mul_pred_le hDf B) (by norm_num)
      _ ≤ 4 / D := by
          have hfl : D ≤ 2 * ⌊D⌋₊ := by
            have h1 := Nat.lt_floor_add_one D
            have h2 : (1 : ℝ) ≤ ⌊D⌋₊ := by exact_mod_cast hDf
            linarith
          have : (0 : ℝ) < ⌊D⌋₊ := by exact_mod_cast hDf
          rw [mul_one_div, div_le_div_iff₀ this (by linarith)]
          linarith
  have hsum0 : 0 ≤ ∑ p ∈ P, moebiusSqDivTotientSq p :=
    sum_nonneg fun p _ ↦ moebiusSqDivTotientSq_nonneg p
  have h4D : 4 / D ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  calc ∑ s ∈ S, moebiusSqDivTotientSq s ≤ ∏ p ∈ P, (1 + moebiusSqDivTotientSq p) - 1 := hmain
    _ ≤ Real.exp (∑ p ∈ P, moebiusSqDivTotientSq p) - 1 := by
        linarith [prod_one_add_le_exp_sum P fun p _ ↦ moebiusSqDivTotientSq_nonneg p]
    _ ≤ (∑ p ∈ P, moebiusSqDivTotientSq p) * Real.exp 4 := exp_sub_one_le hsum0 (by linarith)
    _ ≤ 4 / D * Real.exp 4 := mul_le_mul_of_nonneg_right hsum (Real.exp_pos 4).le
    _ = 4 * Real.exp 4 / D := by ring

/-- **Tail of `∑ μ² / φ²`**, existential form: there is `C` such that for all `D ≥ 1` and all
finite sets `S` of integers `s ≥ 2` whose prime factors all exceed `D`,
`∑_{s ∈ S} μ(s)² / φ(s)² ≤ C / D`. -/
private theorem exists_sum_moebius_sq_div_totient_sq_le_of_lt : ∃ C : ℝ, ∀ D : ℝ, 1 ≤ D →
    ∀ S : Finset ℕ, (∀ s ∈ S, 2 ≤ s ∧ ∀ p ∈ s.primeFactors, D < p) →
      ∑ s ∈ S, ((moebius s : ℤ) : ℝ) ^ 2 / (s.totient : ℝ) ^ 2 ≤ C / D :=
  ⟨4 * Real.exp 4, fun _ hD _ hS ↦ sum_moebius_sq_div_totient_sq_le_of_lt hD hS⟩

/-- **`∑ μ² / φ²` is bounded**: `∑_{s ∈ S} μ(s)² / φ(s)² ≤ e²` for every finite set `S`. -/
theorem sum_moebius_sq_div_totient_sq_le (S : Finset ℕ) :
    ∑ s ∈ S, ((moebius s : ℤ) : ℝ) ^ 2 / (s.totient : ℝ) ^ 2 ≤ Real.exp 2 := by
  simp_rw [moebius_sq_div_totient_sq_eq]
  set B := S.sup id
  set P := Nat.primesLE B
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hSP : ∀ s ∈ S, s.primeFactors ⊆ P := by
    intro s hs p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (le_sup (f := id) hs),
      Nat.prime_of_mem_primeFactors hp⟩
  refine (sum_le_prod_one_add isMultiplicative_moebiusSqDivTotientSq
    moebiusSqDivTotientSq_nonneg (fun n hn ↦ by simp [moebiusSqDivTotientSq_apply, hn]) hP
    hSP).trans ((prod_one_add_le_exp_sum P fun p _ ↦ moebiusSqDivTotientSq_nonneg p).trans
    (Real.exp_le_exp.mpr ?_))
  calc ∑ p ∈ P, moebiusSqDivTotientSq p ≤ ∑ p ∈ P, 2 * (1 / ((p : ℝ) * (p - 1))) :=
        sum_le_sum fun p hp ↦ by
          rw [moebiusSqDivTotientSq_prime (hP p hp)]
          exact one_div_sub_one_sq_le (hP p hp)
    _ ≤ ∑ n ∈ Ioc 1 B, 2 * (1 / ((n : ℝ) * (n - 1))) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun n hn _ ↦ ?_
        · obtain ⟨hpB, hpp⟩ := Nat.mem_primesLE.mp hp
          exact mem_Ioc.mpr ⟨hpp.one_lt, hpB⟩
        · have : (1 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
          have : (0 : ℝ) < n - 1 := by linarith
          positivity
    _ = 2 * ∑ n ∈ Ioc 1 B, 1 / ((n : ℝ) * (n - 1)) := (mul_sum _ _ _).symm
    _ ≤ 2 * (1 / ((1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_one_div_mul_pred_le le_rfl B) (by norm_num)
    _ = 2 := by norm_num

/-- **`∑ μ² / φ²` is bounded**, existential form. -/
private theorem exists_sum_moebius_sq_div_totient_sq_le : ∃ C : ℝ, ∀ S : Finset ℕ,
    ∑ s ∈ S, ((moebius s : ℤ) : ℝ) ^ 2 / (s.totient : ℝ) ^ 2 ≤ C :=
  ⟨Real.exp 2, sum_moebius_sq_div_totient_sq_le⟩

/-- The weight `q ↦ μ(q)² d(q) ^ c / φ(q)`, where `d(q)` is the number of divisors of `q`. -/
private noncomputable def moebiusSqDivisorsPowDivTotient (c : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q ↦ if Squarefree q then (q.divisors.card : ℝ) ^ c / q.totient else 0, by simp⟩

/-- Unfolding `moebiusSqDivisorsPowDivTotient`. -/
private theorem moebiusSqDivisorsPowDivTotient_apply
    (c q : ℕ) : moebiusSqDivisorsPowDivTotient c q =
    if Squarefree q then (q.divisors.card : ℝ) ^ c / q.totient else 0 := rfl

/-- `q ↦ μ(q)² d(q) ^ c / φ(q)` is multiplicative. -/
private theorem isMultiplicative_moebiusSqDivisorsPowDivTotient (c : ℕ) :
    (moebiusSqDivisorsPowDivTotient c).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [moebiusSqDivisorsPowDivTotient_apply], ?_⟩
  intro m n _ _ hmn
  by_cases h1 : Squarefree m
  · by_cases h2 : Squarefree n
    · rw [moebiusSqDivisorsPowDivTotient_apply, moebiusSqDivisorsPowDivTotient_apply,
        moebiusSqDivisorsPowDivTotient_apply, ite_eq_left ((Nat.squarefree_mul hmn).mpr ⟨h1, h2⟩),
        ite_eq_left h1, ite_eq_left h2, Nat.totient_mul hmn, Nat.Coprime.card_divisors_mul hmn]
      push_cast
      rw [mul_pow, mul_div_mul_comm]
    · rw [moebiusSqDivisorsPowDivTotient_apply c (m * n), moebiusSqDivisorsPowDivTotient_apply c n,
        ite_eq_right fun h ↦ h2 ((Nat.squarefree_mul hmn).mp h).2, ite_eq_right h2, mul_zero]
  · rw [moebiusSqDivisorsPowDivTotient_apply c (m * n), moebiusSqDivisorsPowDivTotient_apply c m,
      ite_eq_right fun h ↦ h1 ((Nat.squarefree_mul hmn).mp h).1, ite_eq_right h1, zero_mul]

/-- **Moment bound.** For every `c : ℕ` there is `C : ℕ` such that for all real `x ≥ 3`,
`∑_{q ≤ x} μ(q)² d(q) ^ c / φ(q) ≤ C (log x) ^ C`. -/
private theorem exists_sum_moebius_sq_mul_card_divisors_pow_div_totient_le_log_pow (c : ℕ) :
    ∃ C : ℕ, ∀ x : ℝ, 3 ≤ x →
      ∑ q ∈ Icc 1 ⌊x⌋₊, ((moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ c / q.totient ≤
        C * Real.log x ^ C := by
  set K : ℕ := 49 * 2 ^ (c + 1)
  refine ⟨⌈Real.exp K⌉₊ + K, fun x hx ↦ ?_⟩
  set F := moebiusSqDivisorsPowDivTotient c
  have hF0 : ∀ n, 0 ≤ F n := fun n ↦ by
    simp only [F, moebiusSqDivisorsPowDivTotient_apply]
    split_ifs <;> positivity
  have hterm : ∀ q, ((moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ c / q.totient = F q := by
    intro q
    simp only [F, moebiusSqDivisorsPowDivTotient_apply]
    by_cases hs : Squarefree q
    · have : ((moebius q : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree hs
      rw [ite_eq_left hs, this, one_mul]
    · rw [ite_eq_right hs, moebius_eq_zero_of_not_squarefree hs]
      simp
  simp_rw [hterm]
  set N := ⌊x⌋₊
  set P := Nat.primesLE N
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hSP : ∀ q ∈ Icc 1 N, q.primeFactors ⊆ P := fun q hq p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hq).2,
      Nat.prime_of_mem_primeFactors hp⟩
  have hFp : ∀ p ∈ P, F p ≤ 2 ^ (c + 1) * (1 / (p : ℝ)) := by
    intro p hp
    have hpp := hP p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have h1 : (0 : ℝ) < p - 1 := by linarith
    simp only [F, moebiusSqDivisorsPowDivTotient_apply, ite_eq_left hpp.prime.squarefree,
      Nat.Prime.divisors hpp, Nat.totient_prime hpp]
    rw [card_pair hpp.one_lt.ne, Nat.cast_sub hpp.one_le]
    push_cast
    rw [pow_succ, mul_one_div, div_le_div_iff₀ h1 (by linarith)]
    have : (0 : ℝ) ≤ 2 ^ c := by positivity
    nlinarith
  have hlogx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hsum := sum_primesLE_inv_le_log_log hx
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx
  calc ∑ q ∈ Icc 1 N, F q ≤ ∏ p ∈ P, (1 + F p) :=
        sum_le_prod_one_add (isMultiplicative_moebiusSqDivisorsPowDivTotient c) hF0
          (fun n hn ↦ by simp [moebiusSqDivisorsPowDivTotient_apply, hn]) hP hSP
    _ ≤ Real.exp (∑ p ∈ P, F p) := prod_one_add_le_exp_sum P fun p _ ↦ hF0 p
    _ ≤ Real.exp (K + K * Real.log (Real.log x)) := by
        refine Real.exp_le_exp.mpr ((sum_le_sum hFp).trans ?_)
        rw [← mul_sum]
        have h2c : (0 : ℝ) ≤ 2 ^ (c + 1) := by positivity
        have := mul_le_mul_of_nonneg_left hsum h2c
        simp only [K]
        push_cast
        nlinarith
    _ = Real.exp K * Real.log x ^ K := by
        rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ ((⌈Real.exp K⌉₊ + K : ℕ) : ℝ) * Real.log x ^ (⌈Real.exp K⌉₊ + K) := by
        refine mul_le_mul ?_ (pow_le_pow_right₀ hlogx (by omega)) (by positivity)
          (by positivity)
        push_cast
        have := Nat.le_ceil (Real.exp K)
        have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        linarith

end MathlibExt.NumberTheory.MaynardSieve
