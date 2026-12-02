/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.DerivativeDenominator
import Mathlib.Data.Nat.Digits.Lemmas
import MathlibExt.NumberTheory.Bernoulli.IntegralDerivativeSmallIndices
import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff

/-!
# Kellner's implications for integral Bernoulli derivatives

A positive index with integral first derivative has large-prime part $\mathbb{D}^+_n=1$.
If $\mathbb{D}^+_n>1$ for all $n>192$, the finite sieve and a check of the ten listed indices
identify the set exactly. If instead the distinct-prime count is asymptotic to
$\kappa\sqrt{n}/\log n$ for some real $\kappa>1$, that count is eventually positive and the set
is finite. This proves the two implications without asserting either large-prime hypothesis.

## References

* Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
  Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, pp. 1–11,
  Theorem 3 (p. 3; proof on p. 8), Theorems 5 and 9, and Lemma 17.
* Bernd C. Kellner, *On a product of certain primes*, Journal of Number Theory 179 (2017),
  pp. 126–141, Conjectures 1 and 2 and Figure B1.
* Bernd C. Kellner and Jonathan Sondow, *On Carmichael and polygonal numbers, Bernoulli
  polynomials, and sums of base-$p$ digits*, INTEGERS 21 (2021), Article A52, pp. 1–21,
  Theorem 3.1 (the denominator formula used by the integral-derivative criterion).
-/

namespace MetaMathlibExt

open Filter Asymptotics

private theorem largePart_eq_one_of_mem {n : ℕ} (hn : n ∈ bernoulliIntegralDerivativeIndices 1) :
    bernoulliDiffDenominatorLargePart n = 1 := by
  have hn₁ := (mem_bernoulliIntegralDerivativeIndices_iff.mp hn).1
  have hd := bernoulliDiffDenominatorLargePart_dvd_coprimePart n hn₁
  rw [(bernoulli_derivative_integral_iff n hn₁).1.mp hn] at hd
  exact Nat.dvd_one.mp hd

-- All larger primes are excluded by the universal bound on the digit sum.
private theorem listed_digit_certificate :
    ∀ n p : Fin 61, (n : ℕ) ∈ ({1, 2, 4, 6, 10, 12, 28, 30, 36, 60} : Finset ℕ) →
      (p : ℕ).Prime → ¬ (p : ℕ) ∣ (n : ℕ) → ((p : ℕ).digits n).sum < (p : ℕ) := by
  decide +kernel

private theorem listed_indices_subset :
    ({1, 2, 4, 6, 10, 12, 28, 30, 36, 60} : Set ℕ) ⊆ bernoulliIntegralDerivativeIndices 1 := by
  intro n hn
  have hfin : n ∈ ({1, 2, 4, 6, 10, 12, 28, 30, 36, 60} : Finset ℕ) := by simpa using hn
  have hbounds : 1 ≤ n ∧ n < 61 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfin
    omega
  apply (bernoulli_derivative_integral_iff n hbounds.1).1.mpr
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p hp hd
  have ⟨hnd, hsum⟩ := (prime_dvd_bernoulliDiffDenominatorCoprimePart_iff hp).mp hd
  have hp₆₁ := (hsum.trans (Nat.digit_sum_le p n)).trans_lt hbounds.2
  exact (listed_digit_certificate ⟨n, hbounds.2⟩ ⟨p, hp₆₁⟩ hfin hp hnd).not_ge hsum

/-- **Kellner's large-prime conjectures imply the Bernoulli derivative conjectures.** For
$n \in \mathbb{N}$ let $\mathbb{D}^{+}_n$ be the product of the primes $p > \sqrt{n}$ whose
base-$p$ digit sum $s_p(n)$ satisfies $s_p(n) \ge p$, let $\omega(m)$ be the number of distinct
prime factors of $m$, and let $\overline{\mathcal{S}}$ be the set of $n \ge 1$ such that the
derivative $B_n'(x)$ of the Bernoulli polynomial $B_n(x)$ has integer coefficients. If
$\mathbb{D}^{+}_n > 1$ for every $n > 192$, then
$\overline{\mathcal{S}} = \{1, 2, 4, 6, 10, 12, 28, 30, 36, 60\}$. If there is a real number
$\kappa > 1$ with $\omega(\mathbb{D}^{+}_n) \sim \kappa \sqrt{n} / \log n$ as $n \to \infty$, then
$\overline{\mathcal{S}}$ is finite.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Theorem 3
(`jis-2024-24.2.8-thm-3`). -/
public theorem kellner_conjectures_imply_bernoulli_integral_derivative_conjectures :
    (KellnerLargePartConjecture →
      bernoulliIntegralDerivativeIndices 1 = {1, 2, 4, 6, 10, 12, 28, 30, 36, 60}) ∧
    (KellnerLargePartAsymptoticConjecture → (bernoulliIntegralDerivativeIndices 1).Finite) := by
  constructor
  · intro hlarge
    apply Set.Subset.antisymm ?_ listed_indices_subset
    intro n hn
    by_contra hnot
    have hnlarge := bernoulli_integral_derivative_succ_prime_and_large.2 n hn hnot
    exact (not_lt_of_ge (largePart_eq_one_of_mem hn).le) (hlarge n (by omega))
  · rintro ⟨κ, hκ, h⟩
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < κ * Real.sqrt n / Real.log n :=
      (eventually_ge_atTop 2).mono fun n hn => by
        have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
        exact div_pos (mul_pos (zero_lt_one.trans hκ)
          (Real.sqrt_pos.2 (zero_lt_one.trans hn'))) (Real.log_pos hn')
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_pos hpos)
    apply (Set.finite_Iio N).subset
    intro n hn
    refine Set.mem_Iio.mpr (lt_of_not_ge ?_)
    intro hnN
    have hp := hN n hnN
    rw [largePart_eq_one_of_mem hn] at hp
    simp at hp

end MetaMathlibExt
