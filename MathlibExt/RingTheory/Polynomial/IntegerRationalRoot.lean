/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Data.Int.GCD

/-!
# Rational roots of integer polynomials

If a rational number `c / d` in lowest terms is a root of a polynomial with integer coefficients,
then `c` divides the constant coefficient and `d` divides the leading coefficient. Clearing the
denominator `d ^ m`, with `m` the degree, gives `∑ aᵢ cⁱ d^(m - i) = 0`; every term but the
constant one is a multiple of `c`, and every term but the top one is a multiple of `d`.

Source: J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, Chapter 1,
Proposition 1.11.
-/

namespace MetaMathlibExt

open Polynomial Finset

@[expose] public section

/-- **Rational root theorem.** Let $f = a_m X^m + a_{m-1} X^{m-1} + \dots + a_0$ be a polynomial
with integer coefficients, where $a_m$ is its leading coefficient, and let $r \in \mathbb{Q}$ be a
root of $f$. Write $r = c/d$ with $c, d \in \mathbb{Z}$, $d \ne 0$ and $\gcd(c, d) = 1$. Then $c$
divides $a_0$ and $d$ divides $a_m$.

Source: J. S. Milne, *Fields and Galois Theory*, version 5.10, September 2022, Chapter 1,
subsection "Factoring polynomials", Proposition 1.11, p. 11. -/
public theorem int_rational_root_theorem (f : ℤ[X]) (c d : ℤ) (hd : d ≠ 0)
    (hcd : Int.gcd c d = 1) (hroot : aeval ((c : ℚ) / d) f = 0) :
    c ∣ f.coeff 0 ∧ d ∣ f.leadingCoeff := by
  set m := f.natDegree with hm
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  -- Clearing denominators: `∑ aᵢ cⁱ d^(m - i) = 0`.
  have key : ∑ i ∈ range (m + 1), f.coeff i * c ^ i * d ^ (m - i) = 0 := by
    apply Int.cast_injective (α := ℚ)
    have h := congrArg (· * (d : ℚ) ^ m) hroot
    simp only [aeval_eq_sum_range, zero_mul, Finset.sum_mul] at h
    push_cast
    rw [← h]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [zsmul_eq_mul, div_pow, ← pow_mul_pow_sub (d : ℚ) him]
    field_simp
  have hcop : IsCoprime c d := Int.isCoprime_iff_gcd_eq_one.mpr hcd
  constructor
  · -- Every term but the constant one is a multiple of `c`.
    rw [Finset.sum_range_succ'] at key
    have hrest : c ∣ ∑ i ∈ range m, f.coeff (i + 1) * c ^ (i + 1) * d ^ (m - (i + 1)) :=
      Finset.dvd_sum fun i _ => ⟨f.coeff (i + 1) * c ^ i * d ^ (m - (i + 1)), by ring⟩
    have h0 : c ∣ d ^ m * f.coeff 0 := by
      have : d ^ m * f.coeff 0 =
          -∑ i ∈ range m, f.coeff (i + 1) * c ^ (i + 1) * d ^ (m - (i + 1)) := by
        simp only [pow_zero, mul_one, Nat.sub_zero] at key
        linear_combination key
      rw [this]
      exact hrest.neg_right
    have hg : Int.gcd c (d ^ m) = 1 := Int.isCoprime_iff_gcd_eq_one.mp (hcop.pow_right)
    have := (int_dvd_mul_iff_div_gcd_dvd c (d ^ m) (f.coeff 0)
      (Or.inr (pow_ne_zero m hd))).mp h0
    simpa [hg] using this
  · -- Every term but the top one is a multiple of `d`.
    rw [Finset.sum_range_succ] at key
    have hrest : d ∣ ∑ i ∈ range m, f.coeff i * c ^ i * d ^ (m - i) :=
      Finset.dvd_sum fun i hi => by
        have hpos : m - i = (m - i - 1) + 1 := by
          have := Finset.mem_range.mp hi
          omega
        rw [hpos]
        exact ⟨f.coeff i * c ^ i * d ^ (m - i - 1), by ring⟩
    have htop : d ∣ c ^ m * f.leadingCoeff := by
      have : c ^ m * f.leadingCoeff = -∑ i ∈ range m, f.coeff i * c ^ i * d ^ (m - i) := by
        simp only [Nat.sub_self, pow_zero, mul_one] at key
        rw [Polynomial.leadingCoeff]
        linear_combination key
      rw [this]
      exact hrest.neg_right
    have hg : Int.gcd d (c ^ m) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp (hcop.symm.pow_right)
    have := (int_dvd_mul_iff_div_gcd_dvd d (c ^ m) f.leadingCoeff (Or.inl hd)).mp htop
    simpa [hg] using this

end

end MetaMathlibExt
