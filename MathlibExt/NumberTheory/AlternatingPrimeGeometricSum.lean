/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeometricSumsTwoSquaresAltBigeomPythagorean
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Alternating prime geometric sums as sums of two squares

For an odd prime number of terms and a positive even exponent, the alternating sum is a
special case of the alternating sum in two coprime integers and yields coprime squares.
For a prime `p ≡ 1 [MOD 4]` and any natural exponent, every prime divisor of the
alternating sum is `2` or `1` modulo `4`, and the sum is a sum of two natural squares.
The zero exponent gives `1`; for an odd exponent the proof uses quadratic reciprocity.

## References

* Lorenz Halbeisen, Norbert Hungerbühler, and Franz Lemmermeyer,
  *Geometric Sums as Sums of Two Squares*, INTEGERS 26 (2026), Article A30,
  pp. 1–19, Theorems 5 and 6. The proof below specializes Theorem 6.
  <https://math.colgate.edu/~integers/aa30/aa30.pdf>
  Theorem 7 (pp. 13–14) gives the result for primes congruent to `1` modulo `4`.
* The order calculation for Theorem 7 parallels the nonalternating argument for
  `geomSum_pythagorean` in `MathlibExt.NumberTheory.GeometricSumsTwoSquares`.
* For the characterization by primitive sums of two squares, see the sources
  cited in §1: B. Frénicle de Bessy, *Mémoires de l’Académie Royale des Sciences*,
  vol. V (Paris, 1729), pp. 22–34 and 156–163; E. Grosswald,
  *Representations of Integers as Sums of Squares* (Springer, 1985), Chapter 2;
  and C. Busenhart, L. Halbeisen, N. Hungerbühler, and O. Riesen,
  *On primitive solutions of the diophantine equation x² + y² = M*,
  Open Mathematics 19 (2021), pp. 863–868.
* Koopa Tak-Lun Koo, *Problem 12295*, American Mathematical Monthly 129 (2022),
  no. 1, pp. 86–95, posed the motivating nonalternating problems.
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted

/-- **Alternating geometric sums for odd primes $p$ and even $n$ are sums of two coprime squares.**
Let $p$ be an odd prime, let $n$ be a positive even integer, and let
$S = \sum_{j=0}^{p-1} (-1)^j p^{nj} = 1 - p^n + p^{2n} - \cdots + p^{(p-1)n}$. Then every prime
divisor of $S$ is $2$ or congruent to $1$ modulo $4$, and there are coprime natural numbers
$a, b$ with $S = a^2 + b^2$.

Source: Lorenz Halbeisen, Norbert Hungerbühler, and
Franz Lemmermeyer, "Geometric Sums as Sums of Two
Squares", Theorem 5. -/
public theorem altGeomSum_pythagorean (p n : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hn : Even n) (hn0 : 0 < n) :
    (∀ q : ℕ, q.Prime →
      (q : ℤ) ∣ ∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j) →
        q = 2 ∨ q % 4 = 1) ∧
      ∃ a b : ℕ, (∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j)) =
        (a : ℤ) ^ 2 + (b : ℤ) ^ 2 ∧ Nat.Coprime a b := by
  obtain ⟨t, ht⟩ := hn
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (Nat.ne_of_gt hn0) (by simpa using ht)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  have hm0 : 0 < m := by
    have := hp.two_le
    omega
  have hsum :
      (∑ j ∈ Finset.range (2 * m + 1),
        (-1 : ℤ) ^ j * (1 : ℤ) ^ (4 * m - 2 * j) * ((p : ℤ) ^ t.succ) ^ (2 * j)) =
      ∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j) := by
    apply Finset.sum_congr (congrArg Finset.range hm.symm)
    intro j _
    rw [one_pow, mul_one, ← pow_mul, show t.succ * (2 * j) = n * j by
      rw [← Nat.mul_assoc, Nat.mul_two, ← ht]]
  simpa only [hsum] using
    altBigeom_pythagorean 1 ((p : ℤ) ^ t.succ) m isCoprime_one_left hm0

/-- **Alternating geometric sums for primes $p \equiv 1 \pmod 4$ are sums of two squares.**
Let $p$ be a prime with $p \equiv 1 \pmod 4$, let $n \ge 0$ be an integer, and let
$S = \sum_{j=0}^{p-1} (-1)^j p^{nj} = 1 - p^n + p^{2n} - \cdots + p^{(p-1)n}$. Then every prime
divisor of $S$ is $2$ or congruent to $1$ modulo $4$, and there are natural numbers $a, b$ with
$S = a^2 + b^2$.

Source: Lorenz Halbeisen, Norbert Hungerbühler, and
Franz Lemmermeyer, "Geometric Sums as Sums of Two
Squares", Theorem 7. -/
public theorem altGeomSum_pythagorean_one_mod_four (p n : ℕ)
    (hp : p.Prime) (hp4 : p % 4 = 1) :
    (∀ q : ℕ, q.Prime →
      (q : ℤ) ∣ ∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j) →
        q = 2 ∨ q % 4 = 1) ∧
      ∃ a b : ℕ, (∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j)) =
        (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  have hpo := hp.odd_of_ne_two hp2
  let x : ℤ := -(p : ℤ) ^ n
  have hs : (∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j)) =
      ∑ j ∈ Finset.range p, x ^ j := by
    apply Finset.sum_congr rfl
    intro j _
    symm
    calc
      x ^ j = (-1 : ℤ) ^ j * ((p : ℤ) ^ n) ^ j := neg_pow _ _
      _ = _ := by rw [← pow_mul]
  by_cases hn0 : n = 0
  · have h := geom_sum_mul_neg x p
    rw [← hs] at h
    have hone : (∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (p : ℤ) ^ (n * j)) = 1 := by
      simp only [x, hn0, pow_zero, hpo.neg_one_pow] at h
      simp only [hn0, zero_mul, pow_zero, mul_one] at h ⊢
      omega
    rw [hone]
    refine ⟨fun q hq hq1 ↦ ?_, 1, 0, by norm_num⟩
    have hq1' : q = 1 := by
      simpa only [Int.natAbs_natCast, Int.natAbs_one, Nat.dvd_one] using
        (Int.natAbs_dvd_natAbs.mpr hq1)
    exact (hq.ne_one hq1').elim
  rcases Nat.even_or_odd n with hn | _
  · obtain ⟨hprime, a, b, hab, _⟩ := altGeomSum_pythagorean p n hp hp2 hn (Nat.pos_of_ne_zero hn0)
    exact ⟨hprime, a, b, hab⟩
  rw [hs]
  let S : ℤ := ∑ j ∈ Finset.range p, x ^ j
  change (∀ q : ℕ, q.Prime → (q : ℤ) ∣ S → q = 2 ∨ q % 4 = 1) ∧
    ∃ a b : ℕ, S = (a : ℤ) ^ 2 + (b : ℤ) ^ 2
  have hdiv (q : ℕ) (hq : q.Prime) (hd : (q : ℤ) ∣ S) : q = 2 ∨ q % 4 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hqo
    · exact Or.inl rfl
    have hq2 : q ≠ 2 := by omega
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    let z : ZMod q := -(p : ZMod q) ^ n
    have hsum : ∑ j ∈ Finset.range p, z ^ j = 0 := by
      simpa only [S, x, z, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_natCast] using
        (CharP.intCast_eq_zero_iff (ZMod q) q S).2 hd
    have hroot : z ^ p = 1 := by
      apply sub_eq_zero.mp
      rw [← geom_sum_mul, hsum, zero_mul]
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro h
      simp [z, h, zero_pow hn0, zero_pow hp.ne_zero] at hroot
    have hz1 : z ≠ 1 := by
      intro h
      exact hp0 (by simpa [h] using hsum)
    have hdvd : p ∣ q - 1 := by
      rw [← orderOf_eq_prime hroot hz1]
      exact ZMod.orderOf_dvd_card_sub_one (by simpa [z] using pow_ne_zero n hp0)
    have hq1 : (q : ZMod p) = 1 := by
      rw [← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff q 1 p).2 ((Nat.modEq_iff_dvd' hq.pos).2 hdvd).symm
    have hpsq : IsSquare (p : ZMod q) :=
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hq2).mp (hq1 ▸ IsSquare.one)
    obtain ⟨k, hk⟩ := hpo
    have hzsq : IsSquare z := by
      refine ⟨z ^ (k + 1), ?_⟩
      rw [← pow_two, ← pow_mul, show (k + 1) * 2 = p + 1 by omega, pow_succ, hroot, one_mul]
    have hneg : IsSquare (-1 : ZMod q) := by
      simpa only [z, neg_div, div_self (pow_ne_zero n hp0)] using hzsq.div (hpsq.pow n)
    have := ZMod.exists_sq_eq_neg_one_iff.mp hneg
    exact Or.inr (by omega)
  refine ⟨hdiv, ?_⟩
  have hpow : 0 < (p : ℤ) ^ n := pow_pos (by exact_mod_cast hp.pos) _
  have hmul : S * (1 + (p : ℤ) ^ n) = 1 + ((p : ℤ) ^ n) ^ p := by
    simpa only [S, x, sub_neg_eq_add, hpo.neg_pow] using geom_sum_mul_neg x p
  have hS : 0 ≤ S := by
    by_contra! h
    have h₁ := mul_neg_of_neg_of_pos h (show 0 < 1 + (p : ℤ) ^ n by omega)
    have h₂ := pow_pos hpow p
    omega
  have hrep : ∃ a b : ℕ, S.natAbs = a ^ 2 + b ^ 2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hq4
    have hd : (q : ℤ) ∣ S := Int.natAbs_dvd_natAbs.mp (by
      simpa only [Int.natAbs_natCast] using Nat.dvd_of_mem_primeFactors hq)
    rcases hdiv q (Nat.prime_of_mem_primeFactors hq) hd with h | h <;> omega
  obtain ⟨a, b, hab⟩ := hrep
  refine ⟨a, b, ?_⟩
  rw [← Int.natAbs_of_nonneg hS]
  exact_mod_cast hab

end MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted
