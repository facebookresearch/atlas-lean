/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Lagrange

/-!
# Consecutive roots for Reed–Solomon words on a cyclic set of nodes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.9, Eq. (5.2), p. 104. The exercise asks for the
consecutive-root criterion at the powers of a generator of $\mathbb F_q^\times$. Here it is
proved for primitive-root nodes over an arbitrary field, specialized to the finite-field
generator, and supplemented by closure under rotation.
-/

public section

namespace Cslib.CodingTheory.ReedSolomon

open Polynomial Finset

variable {F : Type*} [Field F] {a : F} {n k : ℕ}

private lemma sum_kernel (ha : IsPrimitiveRoot a n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ∑ t : Fin n, (a ^ t.val) ^ j * (a ^ (n - i)) ^ t.val = if j = i then (n : F) else 0 := by
  simp_rw [pow_right_comm a _ j, ← mul_pow, ← pow_add]
  by_cases h : j = i
  · simp [h, Nat.add_sub_of_le hi.le, ha.pow_eq_one]
  · rw [ite_eq_right h, Fin.sum_univ_eq_sum_range]
    have hne : a ^ (j + (n - i)) ≠ 1 := by
      intro he
      apply h (ha.pow_inj hj hi ?_)
      apply mul_right_cancel₀ (pow_ne_zero (n - i) (ha.ne_zero (by omega)))
      rw [← pow_add, he, ← pow_add, Nat.add_sub_of_le hi.le, ha.pow_eq_one]
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, pow_right_comm, ha.pow_eq_one, one_pow, sub_self]

private lemma recover_coeff (ha : IsPrimitiveRoot a n) (p : F[X]) (hp : p.degree < n)
    (i : ℕ) (hi : i < n) :
    (∑ t : Fin n, monomial t.val (p.eval (a ^ t.val))).eval (a ^ (n - i)) = p.coeff i * n := by
  by_cases h0 : p = 0
  · simp [h0]
  have hd := (natDegree_lt_iff_degree_lt h0).mpr hp
  rw [eval_finsetSum]
  simp_rw [eval_monomial, eval_eq_sum_range' hd, sum_mul, mul_assoc]
  rw [sum_comm]
  calc _ = ∑ j ∈ range n, p.coeff j * (if j = i then (n : F) else 0) := by
           refine sum_congr rfl fun j hj ↦ ?_
           rw [← mul_sum, sum_kernel ha hi (mem_range.mp hj)]
       _ = _ := by simp [mul_ite, hi]

/-- **Reed–Solomon membership by consecutive roots.** Let $F$ be a field and $a\in F$.
Let $n$ be the least positive integer such that $a^n=1$, or zero if no such integer exists.
Fix an integer $0\le k\le n$ and a word $c\in F^n$. There is a polynomial $p\in F[X]$ of degree
less than $k$ with $c_i=p(a^i)$ for all $0\le i<n$ if and only if the coefficient polynomial
$C(X)=\sum_{i=0}^{n-1}c_iX^i$ vanishes at $a^\ell$ for every integer $1\le\ell\le n-k$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.9, (5.2), p. 104. The exercise gives the criterion
when $F$ is finite and $a$ generates $F^\times$; it does not state the arbitrary-field form. -/
theorem mem_code_pow_iff_roots (ha : IsPrimitiveRoot a n) (hk : k ≤ n) (c : Fin n → F) :
    c ∈ code (fun i : Fin n ↦ a ^ i.val) k ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n - k → (∑ i : Fin n, monomial i.val (c i)).IsRoot (a ^ ℓ) := by
  let v (i : Fin n) := a ^ i.val
  have hv : Set.InjOn v (univ : Finset (Fin n)) :=
    (show Function.Injective v from fun i j h ↦ Fin.ext (ha.pow_inj i.isLt j.isLt h)).injOn
  constructor
  · intro hc ℓ h₁ h₂
    obtain ⟨p, hp, rfl⟩ := mem_code.mp hc
    have h := recover_coeff ha p (hp.trans_le (by exact_mod_cast hk)) (n - ℓ) (by omega)
    rw [show n - (n - ℓ) = ℓ by omega, (degree_lt_iff_coeff_zero p k).mp hp _ (by omega),
      zero_mul] at h
    exact h
  · intro h
    let p := Lagrange.interpolate univ v c
    have hp : p.degree < n := by simpa [p] using Lagrange.degree_interpolate_lt c hv
    have he : encode v p = c := funext fun i ↦ Lagrange.eval_interpolate_at_node c hv (mem_univ i)
    refine mem_code.mpr ⟨p, (degree_lt_iff_coeff_zero p k).mpr ?_, he⟩
    intro i hki
    by_cases hi : i < n
    · have hn : NeZero n := ⟨by omega⟩
      have hroot := h (n - i) (by omega) (by omega)
      rw [← he] at hroot
      exact (mul_eq_zero.mp ((recover_coeff ha p hp i hi).symm.trans hroot)).resolve_right
        ha.neZero'.out
    · exact (degree_lt_iff_coeff_zero p n).mp hp i (by omega)

/-- **Reed–Solomon root criterion for a finite-field generator.** Let $F$ be a finite field,
let $g$ generate $F^\times$, and put $n=|F|-1$. Fix an integer $0\le k\le n$ and a word
$c\in F^n$. The word is the evaluation of a polynomial of degree less than $k$ over $F$ at the
ordered points $g^0,\ldots,g^{n-1}$ if and only if $C(g^\ell)=0$ for every integer
$1\le\ell\le n-k$, where $C(X)=\sum_{i=0}^{n-1}c_iX^i$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.9, (5.2), p. 104. -/
theorem mem_code_generator_iff_roots [Fintype F] (g : Fˣ) (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g)
    (hk : k ≤ Fintype.card F - 1) (c : Fin (Fintype.card F - 1) → F) :
    c ∈ code (fun i : Fin (Fintype.card F - 1) ↦ (g : F) ^ i.val) k ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ Fintype.card F - 1 - k →
        (∑ i : Fin (Fintype.card F - 1), monomial i.val (c i)).IsRoot ((g : F) ^ ℓ) := by
  apply mem_code_pow_iff_roots _ hk
  apply IsPrimitiveRoot.coe_units_iff.mpr
  have h := IsPrimitiveRoot.orderOf g
  rwa [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card] at h

/-- **Rotation preserves the evaluation code.** With the primitive-root ordering, replacing
$c_i$ by $c_{i+t\bmod n}$ keeps a word inside the same Reed–Solomon code, for every offset $t$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.9, (5.2), p. 104, for the evaluation nodes.
Closure under every cyclic shift is proved here. -/
theorem rotate_mem_code_pow (ha : IsPrimitiveRoot a n) {c : Fin n → F}
    (hc : c ∈ code (fun i : Fin n ↦ a ^ i.val) k) (t : Fin n) :
    (fun i ↦ c (i + t)) ∈ code (fun i : Fin n ↦ a ^ i.val) k := by
  obtain ⟨p, hp, rfl⟩ := mem_code.mp hc
  refine mem_code.mpr ⟨p.comp (C (a ^ t.val) * X), (degree_lt_iff_coeff_zero _ _).mpr ?_, ?_⟩
  · intro i hi
    rw [comp_C_mul_X_coeff, (degree_lt_iff_coeff_zero p k).mp hp _ hi, zero_mul]
  · funext i
    change (p.comp _).eval (a ^ i.val) = p.eval (a ^ (i + t).val)
    have hpow (l : ℕ) : a ^ (l % n) = a ^ l := by rw [ha.eq_orderOf, pow_mod_orderOf]
    rw [eval_comp, eval_mul, eval_C, eval_X, Fin.val_add, hpow, pow_add, mul_comm]

end Cslib.CodingTheory.ReedSolomon
