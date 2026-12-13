/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.PalindromicZeroOneNotIrreducibleCompPowIff
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Tests for Capelli's theorem for polynomial power composition

These tests exercise a prime obstruction at exponent six and a fourth-power obstruction
at exponent eight with no prime obstruction. At exponent twelve, the forward implication
proves irreducibility from separately established irreducibility at exponents two, three,
and four. All three starting integer polynomials are irreducible.

Source: Pradipto Banerjee and Amit Kundu, "On
an Irreducibility Question Concerning Palindromic
Non-cyclotomic 0,1-Polynomials", *INTEGERS* 24 (2024),
Article A71
(<https://math.colgate.edu/~integers/vol24.html>), Theorem 1.2.
-/

set_option autoImplicit false
open Polynomial MathlibExt.Algebra.PalindromicZeroOneWanted

namespace MathlibExtTest.Algebra.PalindromicZeroOneNotIrreducibleCompPowIff

private theorem square_reducible : ¬ Irreducible ((X - C (4 : ℤ)).comp (X ^ 2)) := by
  intro hi
  have hfactor : (X - C (4 : ℤ)).comp (X ^ 2) = (X - C 2) * (X + C 2) := by
    simp only [sub_comp, X_comp, C_comp]
    norm_num only [map_ofNat]
    ring
  have ha := (irreducible_X_sub_C (2 : ℤ)).not_isUnit
  have hb : ¬ IsUnit (X + C (2 : ℤ)) := by
    simpa using (irreducible_X_sub_C (-2 : ℤ)).not_isUnit
  exact (hi.isUnit_or_isUnit hfactor).elim ha hb

example : ¬ Irreducible ((X - C (4 : ℤ)).comp (X ^ 6)) := by
  exact (not_irreducible_comp_pow_iff _ 6 (irreducible_X_sub_C 4) (by decide)).mpr
    (Or.inl ⟨2, Nat.prime_two, by decide, square_reducible⟩)

private theorem square_irreducible : Irreducible (X ^ 2 + C (4 : ℤ)) := by
  have hm := monic_X_pow_add_C (4 : ℤ) (by decide : 2 ≠ 0)
  apply (hm.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by norm_num only [natDegree_X_pow_add_C]) (by norm_num only [natDegree_X_pow_add_C])).mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro a ha
  have hroot := isRoot_of_mem_roots ha
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hroot
  nlinarith [sq_nonneg a]

private theorem fourth_reducible : ¬ Irreducible ((X + C (4 : ℤ)).comp (X ^ 4)) := by
  intro hi
  have hfactor : (X + C (4 : ℤ)).comp (X ^ 4) =
      (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) := by
    simp only [add_comp, X_comp, C_comp]
    norm_num only [map_ofNat]
    ring
  have ha : ¬ IsUnit (X ^ 2 - 2 * X + 2 : ℤ[X]) := by
    apply not_isUnit_of_natDegree_pos
    have hd : (X ^ 2 - 2 * X + 2 : ℤ[X]).natDegree = 2 := by compute_degree <;> norm_num
    omega
  have hb : ¬ IsUnit (X ^ 2 + 2 * X + 2 : ℤ[X]) := by
    apply not_isUnit_of_natDegree_pos
    have hd : (X ^ 2 + 2 * X + 2 : ℤ[X]).natDegree = 2 := by compute_degree <;> norm_num
    omega
  exact (hi.isUnit_or_isUnit hfactor).elim ha hb

private theorem linear_plus_four_irreducible : Irreducible (X + C (4 : ℤ)) := by
  simpa using irreducible_X_sub_C (-4 : ℤ)

example : ¬ Irreducible ((X + C (4 : ℤ)).comp (X ^ 8)) := by
  exact (not_irreducible_comp_pow_iff _ 8 linear_plus_four_irreducible (by decide)).mpr
    (Or.inr ⟨by decide, fourth_reducible⟩)

example : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ 8 ∧
    ¬ Irreducible ((X + C (4 : ℤ)).comp (X ^ p)) := by
  rintro ⟨p, hp, hpd, hred⟩
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (by simpa using hpd : p ∣ 2 ^ 3))
  subst p
  exact hred (by simpa only [add_comp, X_comp, C_comp] using square_irreducible)

private theorem small_binomial_irreducible (n : ℕ) (hn : n ≠ 0) :
    Irreducible (X ^ n - C (2 : ℤ)) := by
  have hm := monic_X_pow_sub_C (2 : ℤ) hn
  have he : (X ^ n - C (2 : ℤ)).IsEisensteinAt (Ideal.span {2}) := by
    constructor
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro i hi
      rw [natDegree_X_pow_sub_C] at hi
      rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C,
        ite_eq_right (Nat.ne_of_lt hi)]
      split_ifs <;> norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [coeff_sub, coeff_X_pow, coeff_C, Ne.symm hn]
  apply he.irreducible
  · exact (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  · exact hm.isPrimitive
  · rw [natDegree_X_pow_sub_C]
    exact Nat.pos_of_ne_zero hn

example : Irreducible ((X - C (2 : ℤ)).comp (X ^ 12)) := by
  have h2 : Irreducible ((X - C (2 : ℤ)).comp (X ^ 2)) := by
    simpa only [sub_comp, X_comp, C_comp] using small_binomial_irreducible 2 (by decide)
  have h3 : Irreducible ((X - C (2 : ℤ)).comp (X ^ 3)) := by
    simpa only [sub_comp, X_comp, C_comp] using small_binomial_irreducible 3 (by decide)
  have h4 : Irreducible ((X - C (2 : ℤ)).comp (X ^ 4)) := by
    simpa only [sub_comp, X_comp, C_comp] using small_binomial_irreducible 4 (by decide)
  by_contra hred
  rcases (not_irreducible_comp_pow_iff _ 12 (irreducible_X_sub_C 2) (by decide)).mp hred
      with ⟨p, hp, hpd, h⟩ | ⟨_, h⟩
  · rcases hp.dvd_mul.mp (by simpa using hpd : p ∣ 2 ^ 2 * 3) with hp2 | hp3
    · have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow hp2)
      subst p
      exact h h2
    · have heq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hp3
      subst p
      exact h h3
  · exact h h4

end MathlibExtTest.Algebra.PalindromicZeroOneNotIrreducibleCompPowIff
