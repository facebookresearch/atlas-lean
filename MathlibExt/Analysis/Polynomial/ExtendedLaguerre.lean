/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The extended Laguerre inequalities for a real polynomial -/

public noncomputable section
namespace Polynomial
open Finset Complex
open scoped ComplexOrder ComplexConjugate

/-- **Extended Laguerre expression.** For a real polynomial $p$, a real point $x$, and $n\ge0$,
let $L_n[p](x)$ be the sum over $0\le j\le2n$ of
$(-1)^{n+j}p^{(j)}(x)p^{(2n-j)}(x)/(j!(2n-j)!)$.

Source: D. A. Cardon, *Extended Laguerre inequalities and a criterion for real zeros*, in
*Progress in Analysis and Its Applications*, World Scientific (2010), 143–149,
[DOI](https://doi.org/10.1142/9789814313179_0019), read in
[arXiv:0911.1122v1](https://arxiv.org/pdf/0911.1122v1), §1, (1.2), p. 1, with the binomial
coefficient divided by $(2n)!$ written as reciprocal factorials. -/
@[expose] def extendedLaguerre (p : ℝ[X]) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (2 * n + 1), (-1 : ℝ) ^ (n + j) * ((derivative^[j] p).eval x / j.factorial) *
    ((derivative^[2 * n - j] p).eval x / (2 * n - j).factorial)

namespace ExtendedLaguerre
private def dilate (a : ℂ) (f : ℂ[X]) := f.comp (C a * X)
private lemma coeff_dilate (a : ℂ) (f : ℂ[X]) (j : ℕ) :
    (dilate a f).coeff j = f.coeff j * a ^ j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [dilate, add_comp, coeff_add, add_mul] at *; rw [hf, hg]
  | monomial k b =>
    rw [dilate, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]; split_ifs <;> simp_all

private def pair (f : ℂ[X]) := dilate I f * dilate (-I) f
private lemma taylor_normalized (p : ℝ[X]) (x : ℝ) (j : ℕ) :
    (taylor x p).coeff j = (derivative^[j] p).eval x / j.factorial := by
  have h := congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := j)) p
  change j.factorial • hasseDeriv j p = derivative^[j] p at h
  rw [← h, nsmul_eq_mul, taylor_coeff, eval_mul]; simp [Nat.factorial_ne_zero]

private lemma phase (n j : ℕ) (hj : j ≤ 2 * n) :
    I ^ j * (-I) ^ (2 * n - j) = (-1 : ℂ) ^ (n + j) := by
  calc
    _ = (-1 : ℂ) ^ j * ((-I) ^ j * (-I) ^ (2 * n - j)) := by rw [← mul_assoc, ← mul_pow]; simp
    _ = _ := by
      rw [← pow_add, Nat.add_sub_of_le hj, pow_mul, pow_add]; simp [Complex.I_sq, mul_comm]

private lemma even_coeff (p : ℝ[X]) (x : ℝ) (n : ℕ) :
    (pair ((taylor x p).map Complex.ofRealHom)).coeff (2 * n) = (p.extendedLaguerre n x : ℂ) := by
  simp only [pair, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_dilate,
    coeff_map, Complex.ofRealHom_eq_coe, extendedLaguerre, Complex.ofReal_sum]
  apply sum_congr rfl; intro j hj
  have e := phase n j (by simpa using hj)
  rw [taylor_normalized, taylor_normalized]; push_cast; rw [← e]; ring

private lemma odd_coeff (f : ℂ[X]) (n : ℕ) : (pair f).coeff (2 * n + 1) = 0 := by
  have eq : dilate (-1) (pair f) = pair f := by
    apply Polynomial.funext; intro y
    simp only [dilate, pair, eval_comp, eval_mul, eval_C, eval_X, one_mul, mul_neg, neg_mul,
      neg_neg]; rw [mul_comm]
  have e := congrArg (fun P : ℂ[X] ↦ P.coeff (2 * n + 1)) eq
  change (dilate _ _).coeff _ = _ at e; rw [coeff_dilate, pow_succ, pow_mul] at e
  simp only [neg_one_sq, one_pow, mul_neg_one] at e
  exact neg_eq_self.mp e

private lemma deg (a : ℂ) (ha : a ≠ 0) (f : ℂ[X]) : (dilate a f).natDegree = f.natDegree := by
  simp [dilate, natDegree_comp, natDegree_C_mul_X _ ha]

private lemma top (p : ℝ[X]) (x : ℝ) : p.extendedLaguerre p.natDegree x = p.leadingCoeff ^ 2 := by
  let f := (taylor x p).map Complex.ofRealHom
  have d : f.natDegree = p.natDegree := by simp [f]
  have e := coeff_mul_degree_add_degree (dilate I f) (dilate (-I) f)
  rw [← coeff_natDegree, ← coeff_natDegree, deg I I_ne_zero, deg (-I) (neg_ne_zero.mpr I_ne_zero),
    d, ← two_mul] at e
  change (pair f).coeff _ = _ at e
  rw [even_coeff, coeff_dilate, coeff_dilate] at e
  simp only [f, coeff_map, coeff_taylor_natDegree, ofRealHom_eq_coe] at e
  have ii : I ^ p.natDegree * (-I) ^ p.natDegree = 1 := by rw [← mul_pow]; simp
  apply Complex.ofReal_injective; push_cast; rw [e]
  linear_combination (p.leadingCoeff : ℂ) ^ 2 * ii

private lemma value (p : ℝ[X]) (x y : ℝ) :
    (pair ((taylor x p).map Complex.ofRealHom)).eval (y : ℂ) =
      ((‖(p.map Complex.ofRealHom).eval ((x : ℂ) + y * I)‖ ^ 2 : ℝ) : ℂ) := by
  let q := p.map Complex.ofRealHom
  have tr (v : ℂ) : ((taylor x p).map Complex.ofRealHom).eval v = q.eval (v + x) := by
    simp [q, taylor_apply, map_comp, eval_comp]
  have conj_eval (z : ℂ) : conj (q.eval z) = q.eval (conj z) := by
    have h := eval_map_apply (p := q) (f := starRingEnd ℂ) z
    have eq : q.map (starRingEnd ℂ) = q := by ext i; simp [q]
    simpa only [eq] using h.symm
  simp only [pair, eval_mul, dilate, eval_comp, eval_C, eval_X, tr]
  rw [Complex.ofReal_pow, ← Complex.mul_conj', conj_eval]; simp [q, mul_comm, add_comm]

private lemma eval_even (f : ℂ[X]) (t : ℂ) (n : ℕ) :
    ∑ j ∈ range (2 * n), (pair f).coeff j * t ^ j =
      ∑ i ∈ range n, (pair f).coeff (2 * i) * t ^ (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, odd_coeff]
    simp only [zero_mul, add_zero]; rw [ih, sum_range_succ]

private lemma nonnegative (f : ℝ[X]) (sp : f.Splits) :
    ∀ j, 0 ≤ (pair (f.map Complex.ofRealHom)).coeff j := by
  induction sp using Submonoid.closure_induction with
  | mem a ha =>
    rcases ha with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · intro j; simp only [pair, dilate, map_C, C_comp, ← C_mul, coeff_C, ofRealHom_eq_coe]
      split_ifs
      · exact_mod_cast mul_self_nonneg r
      · exact le_rfl
    · have e : pair ((X + C r).map Complex.ofRealHom) = C ((r : ℂ) ^ 2) + X ^ 2 := by
        apply Polynomial.funext; intro z
        simp only [pair, dilate, eval_mul, eval_comp, eval_add, eval_X, eval_C, Polynomial.map_add,
          map_X, map_C, ofRealHom_eq_coe, eval_pow]; ring_nf; rw [I_sq]; ring
      intro j; rw [e, coeff_add, coeff_C, coeff_X_pow]
      have hr : (0 : ℂ) ≤ (r : ℂ) ^ 2 := by exact_mod_cast sq_nonneg r
      split_ifs <;> simp_all
  | one => intro j; simp [pair, dilate, coeff_one]; split_ifs <;> simp
  | mul a b _ _ ha hb =>
    have e : pair ((a * b).map Complex.ofRealHom) = pair (a.map Complex.ofRealHom) *
        pair (b.map Complex.ofRealHom) := by simp [pair, dilate, mul_comp]; ring
    intro j; rw [e, coeff_mul]; exact sum_nonneg fun t _ ↦ mul_nonneg (ha _) (hb _)
end ExtendedLaguerre

open ExtendedLaguerre in
/-- **Generating identity for the extended Laguerre expressions.** For real $x,y$ and a real
polynomial $p$ of degree $d$, $|p(x+iy)|^2=\sum_{n=0}^d L_n[p](x)y^{2n}$.

Source: D. A. Cardon, *Extended Laguerre inequalities and a criterion for real zeros*, in
*Progress in Analysis and Its Applications*, World Scientific (2010), 143–149,
[DOI](https://doi.org/10.1142/9789814313179_0019), read in
[arXiv:0911.1122v1](https://arxiv.org/pdf/0911.1122v1), §2, (2.2)–(2.4) and the following
paragraph on p. 2, for $g(z)=1+z^2$, specialized to real polynomials. -/
theorem norm_sq_eval_eq_sum_extendedLaguerre (p : ℝ[X]) (x y : ℝ) :
    ‖(p.map Complex.ofRealHom).eval ((x : ℂ) + y * I)‖ ^ 2 =
      ∑ n ∈ range (p.natDegree + 1), p.extendedLaguerre n x * y ^ (2 * n) := by
  let f := (taylor x p).map Complex.ofRealHom
  have d : f.natDegree = p.natDegree := by simp [f]
  have lim : (pair f).natDegree < 2 * (p.natDegree + 1) := by
    have h := natDegree_mul_le (p := dilate I f) (q := dilate (-I) f)
    rw [deg I I_ne_zero, deg (-I) (neg_ne_zero.mpr I_ne_zero), d] at h; dsimp [pair]; omega
  apply Complex.ofReal_injective; rw [← value, eval_eq_sum_range' lim, eval_even]
  simp only [f, even_coeff, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]

open ExtendedLaguerre in
/-- **Extended Laguerre criterion for real roots.** A nonzero real polynomial $p$ of degree $d$
splits over the reals if and only if $L_n[p](x)\ge0$ for every real $x$ and $1\le n\le d$.
The test is empty for a nonzero constant; roots need not be simple.

Source: D. A. Cardon, *Extended Laguerre inequalities and a criterion for real zeros*, in
*Progress in Analysis and Its Applications*, World Scientific (2010), 143–149,
[DOI](https://doi.org/10.1142/9789814313179_0019), read in
[arXiv:0911.1122v1](https://arxiv.org/pdf/0911.1122v1), §1, Theorem 1.1, (1.2)–(1.3), p. 1,
and §2, Corollary 2.2, p. 2. This is the finite polynomial case. Cardon credits the forward
implication to Patrick [7, Theorem 1] and the converse to Csordas and Varga [4, Theorem 2.9]
(originals not read). -/
theorem splits_iff_extendedLaguerre (p : ℝ[X]) (hp : p ≠ 0) : p.Splits ↔ ∀ x : ℝ, ∀ n : ℕ,
    1 ≤ n → n ≤ p.natDegree → 0 ≤ p.extendedLaguerre n x := by
  constructor
  · intro sp x n _ _; have h := nonnegative (taylor x p) (sp.taylor x) (2 * n)
    rw [even_coeff] at h; exact_mod_cast h
  · intro h
    apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _); intro z hz
    refine ⟨z.re, ?_⟩; change (z.re : ℂ) = z
    refine Complex.ext (by simp) ?_; change 0 = z.im
    by_contra ne
    have zero := (isRoot_of_mem_roots hz).eq_zero
    have e := norm_sq_eval_eq_sum_extendedLaguerre p z.re z.im
    rw [Complex.re_add_im, zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at e
    have nn (n : ℕ) (hn : n ∈ range (p.natDegree + 1)) :
        0 ≤ p.extendedLaguerre n z.re * z.im ^ (2 * n) := by
      apply mul_nonneg _ (by rw [pow_mul]; positivity)
      by_cases n0 : n = 0
      · subst n; simp [extendedLaguerre, ← sq, sq_nonneg]
      · exact h _ _ (by omega) (by simpa using hn)
    have lead := single_le_sum nn (show p.natDegree ∈ range (p.natDegree + 1) by simp)
    rw [top] at lead
    have pp := mul_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hp))
      (show 0 < z.im ^ (2 * p.natDegree) by
        rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (Ne.symm ne)) _)
    linarith

end Polynomial
