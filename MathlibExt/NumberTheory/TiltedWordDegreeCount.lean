/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Exponential weights for words of bounded total degree

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §2, proof of Proposition 2.5.
-/

namespace Finset

/-- **Weight enumerator for bounded exponent words.**
For natural numbers $n,q$, let a word $a=(a_1,\ldots,a_n)$ have letters in
$\{0,\ldots,q-1\}$, and write $|a|=\sum_i a_i$. For any element $t$ of a commutative
semiring, $\sum_a t^{|a|}=(\sum_{j=0}^{q-1}t^j)^n$. The sums include the empty word when $n=0$.
This is a corollary of Mathlib: `Fintype.sum_pow` at $f(j)=t^j$, followed by
`Finset.prod_pow_eq_pow_sum`.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §2, proof of Proposition 2.5, pp. 11–12, for a ternary alphabet. The general finite-alphabet form is derived here. -/
public theorem bounded_word_weight_enumerator {R : Type*} [CommSemiring R] (q n : ℕ) (t : R) :
    ∑ a : Fin n → Fin q, t ^ (∑ i, (a i).val) = (∑ j : Fin q, t ^ j.val) ^ n := by
  rw [Fintype.sum_pow]; simp only [prod_pow_eq_pow_sum]

/-- **Exponential bound for low-degree monomials.**
Let $n,q,D$ be natural numbers, and let $L$ be the set of words of length $n$ over
$\{0,\ldots,q-1\}$ whose entries sum to at most $D$. For each real $0<t\le1$,
$|L|t^D\le(\sum_{j=0}^{q-1} t^j)^n$. In monomial language, $L$ lists exponent vectors
in $n$ variables with individual exponents below $q$ and total degree at most $D$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §2, proof of Proposition 2.5, pp. 11–12. The arbitrary alphabet and degree cutoff are derived here from the weighted count. -/
public theorem card_low_degree_words_mul_pow_le (q n D : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ((univ.filter fun a : Fin n → Fin q => (∑ i, (a i).val) ≤ D).card : ℝ) * t ^ D ≤
      (∑ j : Fin q, t ^ j.val) ^ n := by
  let L := univ.filter fun a : Fin n → Fin q => (∑ i, (a i).val) ≤ D
  rw [← bounded_word_weight_enumerator]
  calc
    (L.card : ℝ)*t^D = ∑ _ ∈ L, t^D := by simp
    _ ≤ ∑ a ∈ L, t^(∑ i, (a i).val) := sum_le_sum fun _ ha =>
      pow_le_pow_of_le_one ht.le ht' (mem_filter.mp ha).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pow_nonneg ht.le _)

end Finset
