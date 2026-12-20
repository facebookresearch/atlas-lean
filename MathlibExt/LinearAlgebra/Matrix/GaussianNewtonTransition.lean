/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Gaussian transitions between Newton polynomials

The rows of a lower triangular matrix expand the Newton polynomials with geometric nodes
$a,aq,aq^2,\ldots$ in the corresponding family at $b$. Passing through a third family is
ordinary matrix multiplication in row order. All entries are polynomial expressions, with
no divisions by differences of nodes.
-/

namespace Matrix

open Finset Polynomial MathlibExt

variable {R : Type*} [CommRing R]

/-- **Geometric-node Newton polynomials.** The polynomial of index $i$ is
$N_i^a(x)=\prod_{r<i}(x-aq^r)$, with $N_0^a=1$. The nodes need not be distinct.

Source: S. Albeverio and A. Kosyak, *q-Pascal's triangle and irreducible representations of
the braid group B3 in arbitrary dimension*,
[arXiv:0803.2778v2](https://arxiv.org/pdf/0803.2778v2#page=57) (2008),
Lemma 29 (110)–(112), p. 57, give a $q$-Pascal inverse. The parameterized Newton polynomials
used to extend that identity are defined here. -/
@[expose] public noncomputable def geometricNewton (q a : R) (i : ℕ) : R[X] :=
  ∏ r ∈ range i, (X - C (a * q ^ r))

/-- **Gaussian Newton transition matrix.** Row $i$ lists the coefficients of $N_i^a$ in the
ordered family $N_0^b,\ldots,N_{n-1}^b$. Its entry in column $j\le i$ is the Gaussian binomial
coefficient times $\prod_{r<i-j}(b-aq^r)$. Entries above the diagonal are zero.

Source: S. Albeverio and A. Kosyak, *q-Pascal's triangle and irreducible representations of
the braid group B3 in arbitrary dimension*,
[arXiv:0803.2778v2](https://arxiv.org/pdf/0803.2778v2#page=57) (2008),
Lemma 29 (110)–(112), p. 57, give the $q$-Pascal matrix and its inverse in reversed indices.
The two-parameter matrix over a commutative ring is defined here. -/
@[expose] public def gaussianNewtonTransition (q a b : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j => gaussBinom q i.val j.val * ∏ r ∈ range (i.val - j.val), (b - a * q ^ r)

namespace GaussianNewton

private abbrev w (q a b : R) (i j : ℕ) :=
  gaussBinom q i j * ∏ r ∈ range (i - j), (b - a * q ^ r)
private def prev (v : ℕ → R) : ℕ → R
  | 0 => 0
  | j + 1 => v j

private theorem recur (q a b : R) (n k : ℕ) :
    w q a b (n + 1) k = prev (w q a b n) k + w q a b n k * (b * q ^ k - a * q ^ n) := by
  cases k with
  | zero => simp [w, prev, prod_range_succ]
  | succ k =>
    simp only [w, prev, gaussBinom_succ_succ, Nat.succ_sub_succ_eq_sub, add_mul]
    by_cases h : k + 1 ≤ n
    · have hp : (∏ r ∈ range (n - k), (b - a * q ^ r)) =
          (∏ r ∈ range (n - (k + 1)), (b - a * q ^ r)) * (b - a * q ^ (n - (k + 1))) := by
        rw [← prod_range_succ, show n - (k + 1) + 1 = n - k by omega]
      have hq : q ^ n = q ^ (k + 1) * q ^ (n - (k + 1)) := by rw [← pow_add]; congr 1; omega
      rw [hp, hq]; ring
    · rw [gaussBinom_eq_zero_of_lt q n (k + 1) (by omega)]; ring

private theorem step (q a b : R) (n j : ℕ) :
    geometricNewton q b j * (X - C (a * q ^ n)) = geometricNewton q b (j + 1) +
      C (b * q ^ j - a * q ^ n) * geometricNewton q b j := by
  simp only [geometricNewton, prod_range_succ, map_sub]; ring

private theorem expand (q a b : R) (n : ℕ) : geometricNewton q a n =
    ∑ j ∈ range (n + 1), C (w q a b n j) * geometricNewton q b j := by
  induction n with
  | zero => simp [geometricNewton, w]
  | succ n ih =>
    have hn : geometricNewton q a (n + 1) = geometricNewton q a n * (X - C (a * q ^ n)) :=
      prod_range_succ ..
    rw [hn, ih, sum_mul]
    simp_rw [mul_assoc, step, mul_add]; rw [sum_add_distrib]
    simp_rw [recur, map_add, add_mul]; rw [sum_add_distrib]; congr 1
    · rw [sum_range_succ' _ (n + 1)]; simp only [prev, map_zero, zero_mul, add_zero]
    · rw [sum_range_succ _ (n + 1)]
      simp only [w, gaussBinom_eq_zero_of_lt q n (n + 1) (by omega), zero_mul,
        map_zero, add_zero, map_mul, mul_assoc]

private theorem expand_fin (q a b : R) {n : ℕ} (i : Fin n) : geometricNewton q a i.val =
    ∑ j : Fin n, C (gaussianNewtonTransition q a b n i j) * geometricNewton q b j.val := by
  change geometricNewton q a i.val =
    ∑ j : Fin n, C (w q a b i.val j.val) * geometricNewton q b j.val
  rw [expand q a b i.val, Fin.sum_univ_eq_sum_range (fun j => C (w q a b i.val j) *
    geometricNewton q b j)]
  apply sum_subset (range_mono (by omega)); intro j hj hn
  have h : i.val < j := by simpa using hn
  simp [w, gaussBinom_eq_zero_of_lt _ _ _ h]

private theorem unique [Nontrivial R] (q a : R) (n : ℕ) (u v : ℕ → R)
    (h : (∑ j ∈ range n, C (u j) * geometricNewton q a j) =
      ∑ j ∈ range n, C (v j) * geometricNewton q a j) : ∀ j < n, u j = v j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd (j) : (geometricNewton q a j).natDegree = j := by
      rw [geometricNewton, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
    have hm (j) : (geometricNewton q a j).Monic :=
      monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have top (f : ℕ → R) :
        (∑ j ∈ range (n + 1), C (f j) * geometricNewton q a j).coeff n = f n := by
      rw [sum_range_succ, coeff_add, finsetSum_coeff, sum_eq_zero]; swap
      · intro j hj
        have hjn := (hd j).trans_lt (mem_range.mp hj)
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hjn, mul_zero]
      have hc := (hm n).coeff_natDegree; rw [hd n] at hc
      rw [zero_add, coeff_C_mul, hc, mul_one]
    have hn : u n = v n :=
      (top u).symm.trans ((congrArg (fun p : R[X] => p.coeff n) h).trans (top v))
    rw [sum_range_succ, sum_range_succ, hn, add_left_inj] at h
    intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h _ hlt
    · exact hn

private theorem fin_unique (q a : R) {n : ℕ} (u v : Fin n → R)
    (h : (∑ j, C (u j) * geometricNewton q a j.val) = ∑ j, C (v j) * geometricNewton q a j.val) :
    u = v := by
  nontriviality R
  let lift (f : Fin n → R) (j : ℕ) := if hj : j < n then f ⟨j, hj⟩ else 0
  have he (f : Fin n → R) : (∑ j, C (f j) * geometricNewton q a j.val) =
      ∑ j ∈ range n, C (lift f j) * geometricNewton q a j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => C (lift f j) * geometricNewton q a j)]; simp [lift]
  funext i; simpa [lift] using unique q a n (lift u) (lift v) ((he u).symm.trans (h.trans (he v)))
    i.val i.isLt

private theorem compose (q a b c : R) (n : ℕ) :
    gaussianNewtonTransition q a b n * gaussianNewtonTransition q b c n =
      gaussianNewtonTransition q a c n := by
  ext i j
  let T := fun x y : R => gaussianNewtonTransition q x y n
  refine congrFun (f := fun j => (T a b * T b c) i j) (g := fun j => T a c i j) ?_ j
  apply fin_unique q c
  calc
    _ = ∑ k, C (T a b i k) * ∑ l, C (T b c k l) * geometricNewton q c l.val := by
      simp only [Matrix.mul_apply, map_sum, map_mul, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]
    _ = ∑ k, C (T a b i k) * geometricNewton q b k.val := by
      apply sum_congr rfl; intro k _; rw [expand_fin q b c k]
    _ = geometricNewton q a i.val := (expand_fin q a b i).symm
    _ = _ := expand_fin q a c i

private theorem same_grid (q a : R) (n : ℕ) : gaussianNewtonTransition q a a n = 1 := by
  classical
  ext i j; rw [Matrix.one_apply]; by_cases e : i = j
  · subst j; simp [gaussianNewtonTransition]
  · rw [ite_eq_right e]; change w q a a i.val j.val = 0
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => e (Fin.ext h)) with h | h
    · simp [w, gaussBinom_eq_zero_of_lt q _ _ h]
    · have hz : 0 ∈ range (i.val - j.val) := mem_range.mpr (by omega)
      have he : (∏ r ∈ range (i.val - j.val), (a - a * q ^ r)) = 0 := prod_eq_zero hz (by simp)
      simp only [w, he, mul_zero]

private theorem binom_one (n j : ℕ) : gaussBinom (1 : R) n j = (n.choose j : R) := by
  induction n generalizing j with
  | zero => cases j <;> simp
  | succ n ih => cases j with
    | zero => simp
    | succ j => rw [gaussBinom_succ_succ, Nat.choose_succ_succ, Nat.cast_add, ih, ih]; simp

end GaussianNewton

open GaussianNewton

/-- **Newton expansion on two geometric grids.** For every row $i<n$, the polynomial on the
$a$-grid equals the sum of the polynomials on the $b$-grid weighted by row $i$ of $T(a,b)$.
This polynomial identity also holds at repeated nodes and in positive characteristic.

Source: S. Albeverio and A. Kosyak, *q-Pascal's triangle and irreducible representations of
the braid group B3 in arbitrary dimension*,
[arXiv:0803.2778v2](https://arxiv.org/pdf/0803.2778v2#page=57) (2008),
Lemma 29 (110)–(112), p. 57, give the inverse of the $q$-Pascal matrix. The two-grid expansion
is proved here. -/
public theorem geometricNewton_eq_sum_transition (q a b : R) {n : ℕ} (i : Fin n) :
    geometricNewton q a i.val = ∑ j : Fin n,
      C (gaussianNewtonTransition q a b n i j) * geometricNewton q b j.val := expand_fin q a b i

/-- **Composition of Gaussian Newton transitions.** Rows index the family being expanded:
row $i$ of $T(a,b)$ represents $N_i^a$ in the $b$-family. Hence an expansion from $a$ through
$b$ to $c$ gives $T(a,b)T(b,c)=T(a,c)$ in that order. Also $T(a,a)=I$ and
$T(a,b)^{-1}=T(b,a)$. The parameters and $q$ may be arbitrary elements of a commutative ring.

Source: S. Albeverio and A. Kosyak, *q-Pascal's triangle and irreducible representations of
the braid group B3 in arbitrary dimension*,
[arXiv:0803.2778v2](https://arxiv.org/pdf/0803.2778v2#page=57) (2008), Lemma 29 (110)–(112),
p. 57, give the Gaussian Pascal inversion. The composition law and inverse for arbitrary parameters
over a commutative ring are derived here. -/
public theorem gaussianNewtonTransition_comp (q a b c : R) (n : ℕ) :
    let T := fun x y : R => gaussianNewtonTransition q x y n
    T a b * T b c = T a c ∧ T a a = 1 ∧ (T a b)⁻¹ = T b a :=
  ⟨compose q a b c n, same_grid q a n,
    Matrix.inv_eq_right_inv ((compose q a b a n).trans (same_grid q a n))⟩

/-- **Gaussian Pascal inverse and ordinary Pascal shift.** At $(a,b)=(0,1)$ the forward
matrix consists of Gaussian binomial coefficients. The inverse entry in row $i$, column $j$
for $j\le i$ is $(-1)^{i-j}q^{\binom{i-j}{2}}{i\brack j}_q$, and it vanishes above the
diagonal. At $q=1$, for arbitrary $a,b$, the forward entries are the ordinary binomial shifts
$\binom{i}{j}(b-a)^{i-j}$. No element of the coefficient ring is inverted in these entries.

Source: S. Albeverio and A. Kosyak, *q-Pascal's triangle and irreducible representations of
the braid group B3 in arbitrary dimension*,
[arXiv:0803.2778v2](https://arxiv.org/pdf/0803.2778v2#page=57) (2008), Lemma 29 (110)–(112),
p. 57, give the $q$-Pascal inverse in the reverse index order. The specialization over every
commutative ring, including $q=0$, and the shift for
arbitrary $a,b$ at $q=1$ are proved here. -/
public theorem gaussianNewtonTransition_pascal (q a b : R) {n : ℕ} (i j : Fin n) :
    let d := i.val - j.val
    gaussianNewtonTransition q 0 1 n i j = gaussBinom q i.val j.val ∧
    (gaussianNewtonTransition q 0 1 n)⁻¹ i j =
      gaussBinom q i.val j.val * ((-1 : R) ^ d * q ^ d.choose 2) ∧
    gaussianNewtonTransition 1 a b n i j = (i.val.choose j.val : R) * (b - a) ^ d := by
  refine ⟨by simp [gaussianNewtonTransition], ?_, ?_⟩
  · rw [(gaussianNewtonTransition_comp q 0 1 0 n).2.2]
    change w q 1 0 i.val j.val = _
    simp only [w, one_mul, zero_sub, ← neg_one_mul (q ^ _)]
    rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, sum_range_id,
      Nat.choose_two_right]
  · simp [gaussianNewtonTransition, binom_one]

end Matrix
