/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Entropy-matched sources with prescribed independent agreement rankings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 181. Vadhan relates collision probability and entropy of order two. The
equal-Shannon-entropy family realizing arbitrary finite agreement scores is constructed here.

Reading (not proved in Lean here): give each of the $w_a(i)$ symbols of weight $2^i$ the mass
$2^i/Z$. All these laws then have full support, the same Shannon entropy $\log_2 Z - H/Z$
bits and the same largest mass $2^n/Z$, while the probability that $k$ independent draws
coincide is $(b(k)+g(k)\,s(a,k))/Z^k$, so its ranking across sources follows the scores.
-/

@[expose] public section

namespace MathlibExt.Probability.EntropyMatchedAgreementRankings
open Finset Polynomial

private noncomputable def strand (P : ℤ[X]) := X * derivative P

private theorem strandCoeff (P : ℤ[X]) (i : ℕ) : (strand P).coeff i = P.coeff i * i := by
  cases i with
  | zero => simp [strand]
  | succ i => simp [strand, coeff_X_mul, coeff_derivative]

/-- **Matched weight sums with prescribed power sums at powers of two.** Let $A$ be a
finite type, $K$ a finite set of natural numbers with $k \ge 2$ for every $k \in K$, and
$s : A \to \mathbb{N} \to \mathbb{Z}$ any integer scores. Then there are $n \in \mathbb{N}$,
integers $w_a(i)$, integers $N$, $Z$, $H$ and functions $g, b : \mathbb{N} \to \mathbb{Z}$ with
the following properties. For every $a \in A$: $w_a(i) > 0$ for every $i \le n$,
$w_a(n) = 1$, $\sum_{i=0}^{n} w_a(i) = N$, $\sum_{i=0}^{n} w_a(i)\,2^i = Z$ and
$\sum_{i=0}^{n} w_a(i)\,i\,2^i = H$. For every $k \in K$: $g(k) > 0$, and
$\sum_{i=0}^{n} w_a(i)\,(2^i)^k = b(k) + g(k)\,s(a,k)$ for every $a \in A$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 181. Vadhan relates two-draw collision probability to entropy of order two. The
entropy-matched simultaneous realization of finite agreement tables is derived here. -/
theorem realize {A : Type*} [Finite A] (K : Finset ℕ) (large : ∀ k ∈ K, 2 ≤ k)
    (score : A → ℕ → ℤ) :
    ∃ (n : ℕ) (w : A → ℕ → ℤ) (N Z H : ℤ) (g b : ℕ → ℤ),
      (∀ a i, i ≤ n → 0 < w a i) ∧ (∀ a, w a n = 1) ∧
      (∀ a, ∑ i ∈ range (n + 1), w a i = N) ∧
      (∀ a, ∑ i ∈ range (n + 1), w a i * 2 ^ i = Z) ∧
      (∀ a, ∑ i ∈ range (n + 1), w a i * (i : ℤ) * 2 ^ i = H) ∧
      ∀ k ∈ K, 0 < g k ∧ ∀ a,
        (∑ i ∈ range (n + 1), w a i * ((2 : ℤ) ^ i) ^ k) = b k + g k * score a k := by
  classical
  let _ := Fintype.ofFinite A
  let site := fun k : ℕ ↦ (2 : ℤ)^k
  let L := fun k ↦ ∏ j ∈ K.erase k, (X-C (site j) : ℤ[X])^2
  let F := fun a ↦ ∑ k ∈ K, C (score a k)*L k
  let gate : ℤ[X] := (X-1)*(X-C 2)^2
  let P := fun a ↦ gate * F a
  have own (k : ℕ) : 0 < (L k).eval (site k) := by
    simp only [L,eval_prod,eval_pow,eval_sub,eval_X,eval_C]; apply prod_pos; intro j hj
    apply sq_pos_of_ne_zero; apply sub_ne_zero.mpr; intro e
    exact (mem_erase.mp hj).1 ((pow_right_injective₀ (by decide : (0:ℤ)<2) (by decide)) e.symm)
  have off {j k} (hk : k∈K) (ne : k≠j) : (L j).eval (site k)=0 := by
    simp only [L,eval_prod,eval_pow,eval_sub,eval_X,eval_C]
    apply prod_eq_zero (mem_erase.mpr ⟨ne,hk⟩)
    simp
  have val (a k) (hk : k∈K) : (F a).eval (site k)=score a k*(L k).eval (site k) := by
    simp only [F,eval_finsetSum,eval_mul,eval_C]; apply sum_eq_single k
    · intro j _ ne; rw [off hk ne.symm,mul_zero]
    · exact fun h ↦ (h hk).elim
  let n := 1 + ∑ a : A, ((P a).natDegree + (strand (P a)).natDegree)
  have small (a : A) : (P a).natDegree < n ∧ (strand (P a)).natDegree < n := by
    have u := single_le_sum (s := (univ : Finset A))
      (f := fun j ↦ (P j).natDegree + (strand (P j)).natDegree)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
    dsimp [n]; omega
  let base := fun i ↦ 1 + ∑ a : A, |(P a).coeff i|
  let w := fun a i ↦ base i + (P a).coeff i
  let B := fun x : ℤ ↦ ∑ i∈range (n+1),base i*x^i
  let g := fun k ↦ gate.eval (site k)*(L k).eval (site k)
  have add (a) (x : ℤ) : (∑ i∈range (n+1),w a i*x^i)=B x+(P a).eval x := by
    rw [eval_eq_sum_range' (n:=n+1) (by have h := (small a).1; omega)]
    simp only [w,B,add_mul,sum_add_distrib]
  have atOne (a) : (P a).eval 1=0 := by simp [P,gate]
  have atTwo (a) : (P a).eval 2=0 := by simp [P,gate]
  have tilt (a) : (strand (P a)).eval 2=0 := by
    simp [strand,P,gate,derivative_mul,derivative_pow]
  refine ⟨n,w,B 1,B 2,∑ i∈range (n+1),base i*(i:ℤ)*2^i,g,fun k ↦ B (site k),?_,?_,?_,?_,?_,?_⟩
  · intro a i _
    have h := single_le_sum (s := (univ : Finset A)) (f := fun j ↦ |(P j).coeff i|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ a)
    dsimp [w,base]; linarith only [h,neg_abs_le ((P a).coeff i)]
  · intro a; have zero (j : A) : (P j).coeff n=0 := coeff_eq_zero_of_natDegree_lt (small j).1
    simp [w,base,zero]
  · intro a; simpa [atOne] using add a 1
  · intro a; simpa [atTwo] using add a 2
  · intro a
    have deg := (small a).2
    have der := eval_eq_sum_range' (p := strand (P a)) (n := n+1) (by omega) (2:ℤ)
    rw [tilt] at der; simp only [strandCoeff] at der
    simp only [w,add_mul,sum_add_distrib]; linarith only [der]
  · intro k hk
    have big := large k hk
    have four : (2:ℤ) < site k := lt_self_pow₀ (by decide) (by omega)
    have pos : 0 < gate.eval (site k) := by
      simp only [gate, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one]
      exact mul_pos (by omega) (pow_pos (sub_pos.mpr four) _)
    refine ⟨mul_pos pos (own k),?_⟩; intro a
    simp_rw [←pow_mul, Nat.mul_comm _ k, pow_mul]
    rw [add]
    simp only [P,eval_mul,val a k hk,g,site]; ring

end MathlibExt.Probability.EntropyMatchedAgreementRankings
