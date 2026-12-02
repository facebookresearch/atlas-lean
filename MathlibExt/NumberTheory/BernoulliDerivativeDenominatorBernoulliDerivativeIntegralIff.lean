/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import MathlibExt.NumberTheory.Bernoulli.OddRadical
public import MathlibExt.NumberTheory.Bernoulli.PolynomialDenominatorRadical
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.Radical.NatInt
import MathlibExt.NumberTheory.Bernoulli.KellnerSondowBernoulliDenominator

/-!
# Integrality of the derivative of a Bernoulli polynomial

For `n ≥ 1`, the derivative `Bₙ'(x)` has integer coefficients iff `𝔻^⊥ₙ = 1`, iff the
denominator of `Bₙ₋₁(x)` equals `rad(n)`; then `n + 1` is prime. For `k, n ≥ 1`, the denominator
of the `k`-th derivative is one when `n < k`; when `k ≤ n` it is given by a gcd quotient or,
equivalently, a product of primes selected by their digit sums and the falling factorial.

## References

* Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
  Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, pp. 1–11,
  Theorem 9 and Theorem 13 (p. 6, equation (15); proof pp. 9–10).
* Bernd C. Kellner and Jonathan Sondow, *On Carmichael and Polygonal Numbers, Bernoulli
  Polynomials, and Sums of Base-$p$ Digits*, INTEGERS 21 (2021), Article A52, pp. 1–21,
  Theorem 3.1, for the denominator formula used through
  `MathlibExt.NumberTheory.Bernoulli.KellnerSondowBernoulliDenominator`.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial UniqueFactorizationMonoid

private theorem prod_dvd_merge (n : ℕ) :
    (∏ p ∈ (Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ p ∣ n ∧ p ≤ (Nat.digits p n).sum), p) *
      (∏ p ∈ (Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ p ∣ n ∧ (Nat.digits p n).sum < p), p) =
      ∏ p ∈ (Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ p ∣ n), p := by
  have e1 : ((Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ p ∣ n)).filter
      (fun p => p ≤ (Nat.digits p n).sum) =
      (Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ p ∣ n ∧ p ≤ (Nat.digits p n).sum) := by
    ext p
    simp only [Finset.mem_filter]
    tauto
  have e2 : ((Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ p ∣ n)).filter
      (fun p => ¬ p ≤ (Nat.digits p n).sum) =
      (Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ p ∣ n ∧ (Nat.digits p n).sum < p) := by
    ext p
    simp only [Finset.mem_filter, not_le]
    tauto
  rw [← e1, ← e2, Finset.prod_filter_mul_prod_filter_not]

private theorem prod_dvd_eq_radical (n : ℕ) (hn : 1 ≤ n) :
    (∏ p ∈ (Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ p ∣ n), p) = radical n := by
  rw [Nat.radical_eq_prod_primeFactors]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  rw [Finset.mem_filter, Finset.mem_range,
    Nat.mem_primeFactors_of_ne_zero (by omega : n ≠ 0)]
  constructor
  · rintro ⟨-, hp, hdvd⟩
    exact ⟨hp, hdvd⟩
  · rintro ⟨hp, hdvd⟩
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hdvd
    exact ⟨by omega, hp, hdvd⟩

/-- **Factorization of a Bernoulli polynomial denominator.** For $n \ge 2$ the denominator
of $B_{n-1}(x)$ is the coprime part $\mathbb{D}_n^\perp$ times the radical of $n$. -/
public theorem denom_bernoulli_eq_coprime_mul_radical (n : ℕ) (hn : 2 ≤ n) :
    polynomialDenominator (Polynomial.bernoulli (n - 1)) =
      bernoulliDiffDenominatorCoprimePart n * radical n := by
  have hm : 1 ≤ n - 1 := by omega
  have hks := kellner_sondow_bernoulli_denom (n - 1) hm
  rw [polynomialDenominator]
  rw [hks]
  have h1 : n - 1 + 1 = n := by omega
  have h2 : n - 1 + 2 = n + 1 := by omega
  rw [h1, h2] at hks ⊢
  have hA : (∏ p ∈ (Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ ¬ p ∣ n ∧ p ≤ (Nat.digits p n).sum), p) =
      bernoulliDiffDenominatorCoprimePart n := rfl
  rw [← hA]
  rw [mul_assoc]
  congr 1
  rw [prod_dvd_merge, prod_dvd_eq_radical n (by omega)]

/-- **Coprimality of the coprime part.** For every natural number $n$, the product
$\mathbb{D}_n^\perp$ is coprime to $n$. -/
public theorem coprime_coprimePart (n : ℕ) :
    Nat.Coprime (bernoulliDiffDenominatorCoprimePart n) n := by
  rw [bernoulliDiffDenominatorCoprimePart, Nat.coprime_prod_left_iff]
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨-, hprime, hndvd, -⟩ := hp
  exact (hprime.coprime_iff_not_dvd).mpr hndvd

/-- **Integrality of the derivative of a Bernoulli polynomial.** Let $n \ge 1$, let $B_m(x)$
denote the $m$-th Bernoulli polynomial, write $s_p(n)$ for the sum of the base-$p$ digits of $n$,
and let $\mathbb{D}^\perp_n$ be the product of the primes $p$ with $p \nmid n$ and
$s_p(n) \ge p$. Then $B_n'(x)$ has integer coefficients if and only if $\mathbb{D}^\perp_n = 1$,
and $\mathbb{D}^\perp_n = 1$ if and only if the denominator of $B_{n-1}(x)$ equals the radical
$\operatorname{rad}(n)$. Moreover, if $B_n'(x)$ has integer coefficients, then $n + 1$ is prime.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Theorem 9
(`jis-2024-24.2.8-thm-9`). -/
public theorem bernoulli_derivative_integral_iff (n : ℕ) (hn : 1 ≤ n) :
    (n ∈ bernoulliIntegralDerivativeIndices 1 ↔ bernoulliDiffDenominatorCoprimePart n = 1) ∧
    (bernoulliDiffDenominatorCoprimePart n = 1 ↔
      polynomialDenominator (Polynomial.bernoulli (n - 1)) = radical n) ∧
    (n ∈ bernoulliIntegralDerivativeIndices 1 → (n + 1).Prime) := by
  rcases eq_or_ne n 1 with rfl | hne
  · have hleft : 1 ∈ bernoulliIntegralDerivativeIndices 1 :=
      one_mem_bernoulliIntegralDerivativeIndices_one
    have hD1 : bernoulliDiffDenominatorCoprimePart 1 = 1 := by decide +kernel
    have hD0 : polynomialDenominator (Polynomial.bernoulli (1 - 1)) =
        radical 1 := by
      have h0 : (1 : ℕ) - 1 = 0 := rfl
      rw [h0, polynomialDenominator_bernoulli_zero,
        UniqueFactorizationMonoid.radical_one]
    refine ⟨iff_of_true hleft hD1, iff_of_true hD1 hD0, fun _ => Nat.prime_two⟩
  · have hn2 : 2 ≤ n := by omega
    have hfact := denom_bernoulli_eq_coprime_mul_radical n hn2
    have hmem_iff : (n ∈ bernoulliIntegralDerivativeIndices 1 ↔
        polynomialDenominator (Polynomial.bernoulli (n - 1)) ∣ n) := by
      have h := succ_mem_bernoulliIntegralDerivativeIndices_one_iff (n - 1)
      rwa [Nat.sub_add_cancel hn] at h
    have hpart1 : (n ∈ bernoulliIntegralDerivativeIndices 1 ↔
        bernoulliDiffDenominatorCoprimePart n = 1) := by
      rw [hmem_iff]
      constructor
      · intro hdvd
        rw [hfact] at hdvd
        have hdiv : bernoulliDiffDenominatorCoprimePart n ∣ n :=
          dvd_trans (Nat.dvd_mul_right _ _) hdvd
        exact (coprime_coprimePart n).eq_one_of_dvd hdiv
      · intro h1
        rw [hfact, h1, one_mul]
        exact UniqueFactorizationMonoid.radical_dvd_self
    have hpart2 : (bernoulliDiffDenominatorCoprimePart n = 1 ↔
        polynomialDenominator (Polynomial.bernoulli (n - 1)) = radical n) := by
      constructor
      · intro h
        rw [hfact, h, one_mul]
      · intro h
        rw [hfact] at h
        have hpos : 0 < radical n := Nat.radical_pos n
        have h1 : bernoulliDiffDenominatorCoprimePart n * radical n =
            1 * radical n := by
          rw [h, one_mul]
        exact Nat.mul_right_cancel hpos h1
    have hpart3 : (n ∈ bernoulliIntegralDerivativeIndices 1 → (n + 1).Prime) := by
      intro hmem
      have hD : bernoulliDiffDenominatorCoprimePart n = 1 := hpart1.mp hmem
      by_contra hnot
      have hne1 : n + 1 ≠ 1 := by omega
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
      obtain ⟨q, hq⟩ := hdvd
      have hplt : p < n + 1 := by
        have hle : p ≤ n + 1 := Nat.le_of_dvd (by omega) ⟨q, hq⟩
        have hne' : p ≠ n + 1 := by
          intro heq
          rw [heq] at hp
          exact hnot hp
        omega
      have hndvd : ¬ p ∣ n := by
        intro hdvd2
        have hdvd1 : p ∣ n + 1 := ⟨q, hq⟩
        have hsub := Nat.dvd_sub hdvd1 hdvd2
        rw [show n + 1 - n = 1 by omega] at hsub
        exact hp.ne_one (Nat.dvd_one.mp hsub)
      have hmod : n % p + 1 = p := by
        have h0 : (n + 1) % p = 0 := Nat.mod_eq_zero_of_dvd ⟨q, hq⟩
        rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt] at h0
        have hlt := Nat.mod_lt n hp.pos
        have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hsum : p ≤ (Nat.digits p n).sum := le_digit_sum_of_last_digit hp.one_lt (by omega) hmod
      have hmem_filter : p ∈ (Finset.range (n + 1)).filter
          (fun p => p.Prime ∧ ¬ p ∣ n ∧ p ≤ (Nat.digits p n).sum) := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hp, hndvd, hsum⟩
      have hdvdD : p ∣ bernoulliDiffDenominatorCoprimePart n := by
        rw [bernoulliDiffDenominatorCoprimePart]
        exact Finset.dvd_prod_of_mem _ hmem_filter
      rw [hD, Nat.dvd_one] at hdvdD
      exact hp.ne_one hdvdD
    exact ⟨hpart1, hpart2, hpart3⟩

private theorem iterate_derivative_bernoulli (n k : ℕ) :
    derivative^[k] (Polynomial.bernoulli n) =
      (n.descFactorial k : ℚ[X]) * Polynomial.bernoulli (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← C_eq_natCast, derivative_C_mul, C_eq_natCast,
      derivative_bernoulli, ← mul_assoc, ← Nat.cast_mul, Nat.descFactorial_succ,
      mul_comm (n - k), Nat.sub_sub]

private theorem denom_bernoulli_eq_coprime_mul_radical_of_pos (m : ℕ) (hm : 1 ≤ m) :
    polynomialDenominator (Polynomial.bernoulli (m - 1)) =
      bernoulliDiffDenominatorCoprimePart m * radical m := by
  obtain rfl | hm₂ := eq_or_lt_of_le hm
  · have h := congrArg (fun xs : List ℕ => xs.headD 0) bernoulliDiffDenominatorCoprimePart_small
    simp only [List.headD_cons] at h
    rw [h, radical_one, mul_one, polynomialDenominator_bernoulli_zero]
  · exact denom_bernoulli_eq_coprime_mul_radical m hm₂

private theorem bernoulli_coprimePart_div_gcd_eq_prod (m n a c : ℕ) (hmn : m ≤ n)
    (hac : a = m * c) (hc : c ≠ 0) :
    bernoulliDiffDenominatorCoprimePart m /
        Nat.gcd (bernoulliDiffDenominatorCoprimePart m) c =
      ∏ p ∈ (Finset.range (n + 1)).filter
        (fun p => p.Prime ∧ ¬ p ∣ a ∧ p ≤ (p.digits m).sum), p := by
  let A := bernoulliDiffDenominatorCoprimePart m
  have hA : Squarefree A := squarefree_bernoulliDiffDenominatorCoprimePart m
  have hQ : Squarefree (A / A.gcd c) :=
    hA.squarefree_of_dvd ⟨_, (Nat.div_mul_cancel (Nat.gcd_dvd_left A c)).symm⟩
  change A / A.gcd c = _
  rw [← Nat.prod_primeFactors_of_squarefree hQ, Nat.primeFactors_div_gcd hA hc]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_sdiff, Nat.mem_primeFactors_of_ne_zero hA.ne_zero,
    Nat.mem_primeFactors_of_ne_zero hc, Finset.mem_filter, Finset.mem_range_succ_iff]
  constructor
  · rintro ⟨⟨hp, hpA⟩, hpc⟩
    obtain ⟨hpm, hsum⟩ := (prime_dvd_bernoulliDiffDenominatorCoprimePart_iff hp).mp hpA
    exact ⟨(hsum.trans (Nat.digit_sum_le p m)).trans hmn, hp,
      fun hpa => ((hp.dvd_mul.mp (hac ▸ hpa)).elim hpm (fun h => hpc ⟨hp, h⟩)), hsum⟩
  · rintro ⟨-, hp, hpa, hsum⟩
    rw [hac] at hpa
    exact ⟨⟨hp, (prime_dvd_bernoulliDiffDenominatorCoprimePart_iff hp).mpr
      ⟨fun h => hpa (dvd_mul_of_dvd_left h _), hsum⟩⟩,
      fun h => hpa (dvd_mul_of_dvd_right h.2 _)⟩

private theorem gcd_coprimePart_mul_radical (m c : ℕ) :
    Nat.gcd (bernoulliDiffDenominatorCoprimePart m * radical m) (m * c) =
      Nat.gcd (bernoulliDiffDenominatorCoprimePart m) c * radical m := by
  let A := bernoulliDiffDenominatorCoprimePart m
  obtain ⟨q, hq⟩ := (radical_dvd_self (a := m))
  have hqDvd : q ∣ m := ⟨radical m, hq.trans (mul_comm _ _)⟩
  have hqCop := ((coprime_coprimePart m).coprime_dvd_right hqDvd).symm
  have hmul : m * c = (c * q) * radical m := by
    calc
      m * c = (radical m * q) * c := congrArg (· * c) hq
      _ = _ := by ac_rfl
  change Nat.gcd (A * radical m) (m * c) = Nat.gcd A c * radical m
  rw [hmul, Nat.gcd_mul_right, hqCop.gcd_mul_right_cancel_right]

/-- **Denominators of higher derivatives of Bernoulli polynomials.** For $m \ge 0$ let
$\mathfrak{D}_m$ be the denominator of the Bernoulli polynomial $B_m(x)$, and for $k \ge 1$ let
$\mathfrak{D}_n^{(k)}$ be the denominator of the $k$-th derivative $B_n^{(k)}(x)$ of $B_n(x)$.
Write $(n)_k = n(n-1)\cdots(n-k+1)$ for the falling factorial, $s_p(m)$ for the sum of the
base-$p$ digits of $m$, $\operatorname{rad}(n)$ for the product of the primes dividing $n$, and
$\mathbb{D}^{\perp}_m$ for the product of the primes $p \nmid m$ with $s_p(m) \ge p$. Let
$k, n \ge 1$. If $k \le n$, then

$$\mathfrak{D}_n^{(k)} = \frac{\mathfrak{D}_{n-k}}{\gcd(\mathfrak{D}_{n-k}, (n)_k)}
= \frac{\mathbb{D}^{\perp}_{n-k+1}}{\gcd(\mathbb{D}^{\perp}_{n-k+1}, (n)_{k-1})}
= \prod_{p \text{ prime},\ p \le n,\ p \nmid (n)_k,\ s_p(n-k+1) \ge p} p.$$

If $n < k$, then $\mathfrak{D}_n^{(k)} = 1$. No prime $p \le k$ divides $\mathfrak{D}_n^{(k)}$.
Finally, $\mathfrak{D}_n^{(1)} = \mathfrak{D}_{n-1} / \operatorname{rad}(n) = \mathbb{D}^{\perp}_n$.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Theorem 13
(`jis-2024-24.2.8-thm-13`). -/
public theorem bernoulli_higher_derivative_denominator (k n : ℕ) (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (k ≤ n →
      polynomialDenominator (derivative^[k] (Polynomial.bernoulli n)) =
          polynomialDenominator (Polynomial.bernoulli (n - k)) /
            Nat.gcd (polynomialDenominator (Polynomial.bernoulli (n - k))) (n.descFactorial k) ∧
        polynomialDenominator (derivative^[k] (Polynomial.bernoulli n)) =
          bernoulliDiffDenominatorCoprimePart (n - k + 1) /
            Nat.gcd (bernoulliDiffDenominatorCoprimePart (n - k + 1)) (n.descFactorial (k - 1)) ∧
        polynomialDenominator (derivative^[k] (Polynomial.bernoulli n)) =
          ∏ p ∈ (Finset.range (n + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ n.descFactorial k ∧
            p ≤ (Nat.digits p (n - k + 1)).sum), p) ∧
    (n < k → polynomialDenominator (derivative^[k] (Polynomial.bernoulli n)) = 1) ∧
    (∀ p : ℕ, p.Prime → p ≤ k →
      ¬ p ∣ polynomialDenominator (derivative^[k] (Polynomial.bernoulli n))) ∧
    (k = 1 →
      polynomialDenominator (derivative (Polynomial.bernoulli n)) =
          polynomialDenominator (Polynomial.bernoulli (n - 1)) / radical n ∧
        polynomialDenominator (derivative (Polynomial.bernoulli n)) =
          bernoulliDiffDenominatorCoprimePart n) := by
  classical
  have hzero (h : n < k) :
      polynomialDenominator (derivative^[k] (Polynomial.bernoulli n)) = 1 := by
    rw [iterate_derivative_bernoulli, Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero,
      zero_mul, polynomialDenominator_eq_one_iff]
    simp
  have hquot (hkn : k ≤ n) :
      polynomialDenominator (derivative^[k] (Polynomial.bernoulli n)) =
        polynomialDenominator (Polynomial.bernoulli (n - k)) /
          Nat.gcd (polynomialDenominator (Polynomial.bernoulli (n - k))) (n.descFactorial k) := by
    rw [iterate_derivative_bernoulli, polynomialDenominator_natCast_mul _ _
      (Nat.descFactorial_pos.mpr hkn)]
  have hfac (hkn : k ≤ n) :
      n.descFactorial k = (n - k + 1) * n.descFactorial (k - 1) := by
    calc
      n.descFactorial k = n.descFactorial ((k - 1) + 1) := by congr 1; omega
      _ = _ := by rw [Nat.descFactorial_succ, show n - (k - 1) = n - k + 1 by omega]
  have hcop (hkn : k ≤ n) :
      polynomialDenominator (derivative^[k] (Polynomial.bernoulli n)) =
        bernoulliDiffDenominatorCoprimePart (n - k + 1) /
          Nat.gcd (bernoulliDiffDenominatorCoprimePart (n - k + 1)) (n.descFactorial (k - 1)) := by
    have hD := denom_bernoulli_eq_coprime_mul_radical_of_pos (n - k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hD
    rw [hquot hkn, hfac hkn, hD, gcd_coprimePart_mul_radical]
    rw [mul_comm _ (radical (n - k + 1)),
      mul_comm (Nat.gcd _ _) (radical (n - k + 1)),
      Nat.mul_div_mul_left _ _ (Nat.radical_pos _)]
  have hprod (hkn : k ≤ n) :
      polynomialDenominator (derivative^[k] (Polynomial.bernoulli n)) =
        ∏ p ∈ (Finset.range (n + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ n.descFactorial k ∧
          p ≤ (Nat.digits p (n - k + 1)).sum), p := by
    rw [hcop hkn]
    exact bernoulli_coprimePart_div_gcd_eq_prod _ _ _ _ (by omega) (hfac hkn)
      (Nat.descFactorial_pos.mpr (by omega)).ne'
  refine ⟨fun hkn => ⟨hquot hkn, hcop hkn, hprod hkn⟩, hzero, ?_, ?_⟩
  · intro p hp hpk
    by_cases hkn : k ≤ n
    · rw [hprod hkn, hp.prime.dvd_finsetProd_iff]
      rintro ⟨q, hq, hpq⟩
      obtain ⟨-, hq, hnq, -⟩ := Finset.mem_filter.mp hq
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      exact hnq ((Nat.dvd_factorial hp.pos hpk).trans (Nat.factorial_dvd_descFactorial n k))
    · rw [hzero (lt_of_not_ge hkn), Nat.dvd_one]
      exact hp.ne_one
  · rintro rfl
    have hfirst := hcop hn
    simp only [Function.iterate_one, Nat.sub_self, Nat.descFactorial_zero, Nat.gcd_one_right,
      Nat.div_one, Nat.sub_add_cancel hn] at hfirst
    refine ⟨hfirst.trans ?_, hfirst⟩
    exact (Nat.div_eq_of_eq_mul_left (Nat.radical_pos n)
      (denom_bernoulli_eq_coprime_mul_radical_of_pos n hn)).symm

end

end MetaMathlibExt
