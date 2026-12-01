/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
public import MathlibExt.Combinatorics.Enumerative.SignedStirlingFirst
import MathlibExt.Combinatorics.Enumerative.StirlingDescPochhammer
import MathlibExt.NumberTheory.Bernoulli.BernoulliPolynomialFallingFactorial
import MathlibExt.NumberTheory.Bernoulli.KanekoBernoulliStirling
import MathlibExt.NumberTheory.Bernoulli.StirlingInversion

/-!
# Bernoulli numbers via Stirling numbers of the second kind

Farhi's formula expresses each Bernoulli number as an alternating sum of weighted Stirling numbers.
For $1 \le k \le n$, the unshifted convolution of the second-kind Stirling row with the signed
first-kind column, weighted by reciprocal indices, is $\binom{n}{k}B_{n-k}/n$ plus a Kronecker
delta at $k=n-1$.

## References

- Bakir Farhi, *Formulas Involving Bernoulli and Stirling Numbers of Both Kinds*,
  Journal of Integer Sequences 28 (2025), Article 25.2.6, pp. 1–16, Theorem 1, Lemma 3 and
  Corollaries 9 and 10 (Corollary 10, p. 8).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Farhi/farhi26.pdf
- Hans Rademacher, *Topics in Analytic Number Theory*, Springer-Verlag, 1973, Chapter 1,
  §2, Formula (2.2), cited by Farhi for the falling-factorial expression.
- Benjamin Schreyer, *Rigged Horse Numbers and their Modular Periodicity*, Journal of Integer
  Sequences 28 (2025), Article 25.4.1, Proposition 2, used via
  `MetaMathlibExt.descPochhammer_eq_sum_signedStirlingFirst`.
-/

namespace MathlibExt.NumberTheory.BernoulliSecondKindWanted

/-- **Bernoulli numbers via Stirling numbers of the second kind.** Let $B_m$ be the Bernoulli
numbers (with $B_1 = -1/2$) and $S(m, j)$ the Stirling numbers of the second kind. For every
natural number $n$,
$$B_n = \sum_{i=0}^{n} (-1)^i \, \frac{i!}{i+1} \, S(n, i).$$

Source: Bakir Farhi, "Formulas Involving Bernoulli and
Stirling Numbers of Both Kinds", Corollary 9. -/
public theorem bernoulli_eq_sum_stirlingSecond (n : ℕ) :
    bernoulli n =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i *
        ((i.factorial : ℚ) / (i + 1)) *
        (Nat.stirlingSecond n i : ℚ) := by
  rw [MetaMathlibExt.kaneko_bernoulli_stirling_sum, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1, Nat.cast_add, Nat.cast_one]
  exact Finset.sum_congr rfl fun i _ => by ring

open Finset MetaMathlibExt Polynomial in
/-- **Unshifted Stirling convolution formula for Bernoulli numbers.** For natural numbers $k$
and $n$ with $1 \le k \le n$, write $S(m,j)$ for the Stirling numbers of the second kind,
$s(m,j)$ for the signed Stirling numbers of the first kind, and $B_m$ for the Bernoulli numbers
with $B_1 = -\tfrac12$. Then, in $\mathbb{Q}$,
$$
\sum_{i=k}^{n} \frac{S(n,i)\, s(i,k)}{i} = \frac{1}{n} \binom{n}{k} B_{n-k} + \delta_{n-1,k},
$$
where $\delta_{n-1,k}$ is $1$ if $k = n - 1$ and $0$ otherwise.

Source: Bakir Farhi, "Formulas Involving Bernoulli and
Stirling Numbers of Both Kinds", Corollary 10. -/
public theorem sum_stirlingSecond_signed_div_delta (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n,
        (Nat.stirlingSecond n i : ℚ) *
          (MetaMathlibExt.signedStirlingFirst i k : ℚ) / i =
      (1 / (n : ℚ)) * (Nat.choose n k : ℚ) * bernoulli (n - k) +
        (if n - 1 = k then 1 else 0) := by
  have hn : 1 ≤ n := hk.trans hkn
  have hk0 : k ≠ 0 := by omega
  have hcoeff (i : ℕ) : (descPochhammer ℚ i).coeff k = (signedStirlingFirst i k : ℚ) := by
    rw [← descPochhammer_map (Int.castRingHom ℚ), Polynomial.coeff_map,
      descPochhammer_eq_sum_signedStirlingFirst]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases h : k ≤ i
    · simp [h]
    · simp [h, signedStirlingFirst_eq_zero_of_lt (Nat.lt_of_not_ge h)]
  -- Take the nonconstant coefficient in the Bernoulli discrete antiderivative.
  have hBern := congrArg (fun p : Polynomial ℚ => p.coeff k) (bernoulli_poly_eq n)
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right hk0, zero_add,
    Polynomial.coeff_bernoulli, ite_eq_left hkn, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, hcoeff] at hBern
  -- The other term in the second-kind recurrence is the inverse transform of a column.
  have hInv := (stirling_inversion_iff (fun i => (signedStirlingFirst i k : ℚ))
    (fun i => if i = k then 1 else 0)).mp (by
      intro i
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      by_cases h : k ≤ i
      · simp [h]
      · simp [h, signedStirlingFirst_eq_zero_of_lt (Nat.lt_of_not_ge h)]) (n - 1)
  let f (i : ℕ) : ℚ := (Nat.stirlingSecond (n - 1) i : ℚ) * (signedStirlingFirst i k : ℚ)
  have hdelta : (∑ i ∈ Finset.Icc 1 n, f i) = (if n - 1 = k then 1 else 0) := by
    rw [hInv]
    change (∑ i ∈ Finset.Icc 1 n, f i) = ∑ i ∈ Finset.range ((n - 1) + 1), f i
    calc
      _ = ∑ i ∈ Finset.range (n + 1), f i := by
        apply Finset.sum_subset (fun i hi => Finset.mem_range_succ_iff.mpr (Finset.mem_Icc.mp hi).2)
        intro i hi hnot
        have : i = 0 := by
          simp only [Finset.mem_range_succ_iff, Finset.mem_Icc] at hi hnot
          omega
        subst i
        simp [f, signedStirlingFirst_eq_zero_of_lt (by omega : 0 < k)]
      _ = _ := by
        rw [Nat.sub_add_cancel hn, Finset.sum_range_succ]
        simp [f, Nat.stirlingSecond_eq_zero_of_lt (by omega : n - 1 < n)]
  calc
    _ = ∑ i ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n i : ℚ) * (signedStirlingFirst i k : ℚ) / i := by
      apply Finset.sum_subset (Finset.Icc_subset_Icc_left hk)
      intro i hi hnot
      have hlt : i < k := by
        simp only [Finset.mem_Icc] at hi hnot
        omega
      simp [signedStirlingFirst_eq_zero_of_lt hlt]
    _ = (1 / (n : ℚ)) * (∑ i ∈ Finset.Icc 1 n,
        ((n : ℚ) / i * (Nat.stirlingSecond (n - 1) (i - 1) : ℚ)) *
          (signedStirlingFirst i k : ℚ)) + ∑ i ∈ Finset.Icc 1 n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hrec := Nat.stirlingSecond_succ_succ (n - 1) (i - 1)
      rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hi1] at hrec
      rw [hrec]
      push_cast
      dsimp only [f]
      have hnq : (n : ℚ) ≠ 0 := by positivity
      have hiq : (i : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    _ = _ := by rw [← hBern, hdelta]; ring

end MathlibExt.NumberTheory.BernoulliSecondKindWanted
