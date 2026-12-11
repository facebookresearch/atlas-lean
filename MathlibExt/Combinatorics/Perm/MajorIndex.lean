/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PartitionDiamondsEulerMahonian
public import MathlibExt.Combinatorics.Enumerative.PermutationInversions
import Mathlib.Algebra.Ring.GeomSum

/-!
# MacMahon's equidistribution theorem

The major index counts each descent with weight equal to its one-based position. Its generating
polynomial is the same $q$-factorial that enumerates permutations by inversions.

To see the product, set the descent-number variable to $1$ in the Euler–Mahonian recurrence.
The resulting recurrence has a common factor $1-q$, which can be cancelled over $\mathbb Z[q]$.

## Reference

Richard P. Stanley, [*Enumerative Combinatorics*, vol. 1](https://math.mit.edu/~rstan/ec/ec1.pdf),
2nd ed., Proposition 1.4.6 and equations (1.41)–(1.42), p. 41.
-/

@[expose] public section

namespace MetaMathlibExt

open Finset Polynomial

private lemma eulerMahonian_one_X_eq_prod (n : ℕ) :
    eulerMahonian ℤ[X] n 1 X = ∏ k ∈ range n, ∑ i ∈ range (k + 1), (X : ℤ[X]) ^ i := by
  induction n with
  | zero => simp [eulerMahonian, permMaj, permDescentSet]
  | succ n ih =>
    cases n with
    | zero => simp [eulerMahonian_one]
    | succ d =>
      rw [prod_range_succ, ← ih]
      have h := eulerMahonian_succ_recursion ℤ[X] (d + 1) (by omega) 1 X
      simp only [one_mul, sub_self, mul_zero, zero_mul, sub_zero] at h
      apply mul_left_cancel₀ (a := 1 - (X : ℤ[X])) (sub_ne_zero.mpr ?_)
      · rw [h, ← geom_sum_mul_neg]; ac_rfl
      · simpa using (X_ne_C (1 : ℤ)).symm

/-- **Generating polynomial of the major index.** For every $n\ge 0$, the major index
$\operatorname{maj}(w)$, the sum of the one-based descent positions of $w$, satisfies
$$\sum_{w\in S_n} q^{\operatorname{maj}(w)} = \prod_{j=1}^n (1+q+\cdots+q^{j-1}).$$

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Proposition 1.4.6,
equation (1.42), p. 41. -/
theorem sum_X_pow_permMaj (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (X : ℕ[X]) ^ permMaj σ =
      ∏ k ∈ range n, ∑ i ∈ range (k + 1), (X : ℕ[X]) ^ i := by
  apply Polynomial.map_injective (Nat.castRingHom ℤ) Int.ofNat_injective
  simpa only [Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_X,
    eulerMahonian, one_pow, one_mul] using eulerMahonian_one_X_eq_prod n

/-- **Equality of the inversion and major-index generating polynomials.** For every $n\ge 0$,
$$\sum_{w\in S_n} q^{\operatorname{inv}(w)} = \sum_{w\in S_n} q^{\operatorname{maj}(w)},$$
where $\operatorname{inv}$ counts inverted pairs and $\operatorname{maj}$ sums the one-based
descent positions.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., generating-function form of
equation (1.41) immediately preceding Proposition 1.4.6, p. 41. -/
theorem sum_X_pow_permInversionCount_eq_sum_X_pow_permMaj (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (X : ℕ[X]) ^ permInversionCount σ =
      ∑ σ : Equiv.Perm (Fin n), (X : ℕ[X]) ^ permMaj σ :=
  (sum_X_pow_permInversionCount n).trans (sum_X_pow_permMaj n).symm

/-- **Equidistribution of inversions and the major index.** For all natural numbers $n$ and $k$,
there are as many permutations of $n$ letters having exactly $k$ inversions as there are
permutations whose one-based descent positions sum to $k$.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., equation (1.41), p. 41. -/
theorem card_permInversionCount_eq_card_permMaj (n k : ℕ) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => permInversionCount σ = k).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => permMaj σ = k).card := by
  simpa only [finsetSum_coeff, coeff_X_pow, eq_comm (a := k), sum_boole, Nat.cast_id] using
    congrArg (fun p : ℕ[X] => p.coeff k) (sum_X_pow_permInversionCount_eq_sum_X_pow_permMaj n)

end MetaMathlibExt
