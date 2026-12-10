/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Prime-divisibility generating functions over a full period
-/

open Finset Polynomial
open scoped Polynomial
namespace Nat

private lemma countJoint (S T : Finset ℕ) (h : ∀ p ∈ S, p.Prime) (hTS : T ⊆ S) :
    ((range (∏ p ∈ S, p)).filter fun n => T ⊆ S.filter (· ∣ n+1)).card = ∏ p ∈ S \ T, p := by
  have he {n : ℕ} : T ⊆ S.filter (· ∣ n+1) ↔ (∏ p ∈ T, p) ∣ n+1 := by
    constructor
    · intro ha
      have hsub : T ⊆ (n+1).primeFactors := fun p hp => Nat.mem_primeFactors.mpr
        ⟨h p (hTS hp), (mem_filter.mp (ha hp)).2, by omega⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
    · intro ha p hp; exact mem_filter.mpr ⟨hTS hp, (Finset.dvd_prod_of_mem id hp).trans ha⟩
  simp only [he, Nat.card_multiples]
  rw [← Finset.prod_sdiff hTS (f := fun p : ℕ => p)]; exact Nat.mul_div_cancel _
    (Finset.prod_pos fun p hp => (h p (hTS hp)).pos)

/-- **Prime-indicator generating function over a complete period.** Let $S$ be a finite set of
primes and $Q$ their product. If $w(n)$ counts the members of $S$ dividing $n$, then the sum
of $(1+X)^{w(n)}$ for $1\le n\le Q$ is the polynomial $\prod_{p\in S}(p+X)$. Dividing by
$Q$ gives the generating function centered at one for independent Bernoulli parameters $1/p$.

Source: E. Kowalski, [*An introduction to probabilistic number theory*](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf), 10 May 2021, §1.3, Proposition 1.3.7, p. 12 and §2.3, (2.5)–(2.7), p. 27. The complete-period polynomial is derived here. -/
public theorem prime_indicator_generating (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    (∑ n ∈ range (∏ p ∈ S, p), (1 + X : ℕ[X]) ^ (S.filter (· ∣ n + 1)).card) =
      ∏ p ∈ S, ((p : ℕ[X]) + X) := by
  classical
  let A (n : ℕ) := S.filter (· ∣ n+1)
  have term (n : ℕ) : (1+X : ℕ[X])^(A n).card =
      ∑ T ∈ S.powerset, if T ⊆ A n then X^T.card else 0 := by
    rw [← Finset.sum_filter]
    have hset : S.powerset.filter (· ⊆ A n) = (A n).powerset := by
      ext T; simp only [mem_filter, mem_powerset]
      exact ⟨And.right, fun h => ⟨h.trans (filter_subset ..), h⟩⟩
    rw [hset, ← Finset.prod_const (s := A n) (b := (1+X : ℕ[X]))]
    simpa only [prod_const] using (Finset.prod_one_add (f := fun _ : ℕ => (X : ℕ[X])) (A n))
  change (∑ n ∈ range _, (1+X : ℕ[X])^(A n).card) = _
  simp_rw [term]; rw [sum_comm]
  simp_rw [add_comm (↑_ : ℕ[X]) X]
  rw [prod_add]
  apply sum_congr rfl; intro T hT
  rw [← sum_filter, sum_const, nsmul_eq_mul, prod_const]
  have H := countJoint S T hs (mem_powerset.mp hT)
  change ((_:ℕ) : ℕ[X]) * _ = _
  rw [H, Nat.cast_prod, mul_comm]

/-- **Binomial moments of prime divisibility.** Over a full period, the sum of
$\binom{w(n)}k$ is the coefficient of $X^k$ in $\prod_{p\in S}(p+X)$, where $w(n)$ counts
prime divisors drawn from $S$. Multiplication by $k!$ gives the falling-factorial moment sum.

Source: E. Kowalski, [*An introduction to probabilistic number theory*](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf), 10 May 2021, §2.3, (2.5)–(2.7), p. 27. The coefficient formula is derived here from the full-period Bernoulli model. -/
public theorem prime_indicator_binomial_moments (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (k : ℕ) :
    (∑ n ∈ range (∏ p ∈ S, p), ((S.filter (· ∣ n + 1)).card).choose k) =
      (∏ p ∈ S, ((p : ℕ[X]) + X)).coeff k := by
  rw [← prime_indicator_generating S hs, finsetSum_coeff]; simp [coeff_one_add_X_pow]

end Nat
