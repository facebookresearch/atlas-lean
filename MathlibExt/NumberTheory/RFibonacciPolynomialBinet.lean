/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.NumberTheory.RFibonacciPolynomialSum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Binet formula for the r-Fibonacci polynomials

For `1 ≤ r`, if the characteristic polynomial `X^(r+1) - x * X^r - y` splits over a field
into pairwise distinct linear factors, its roots give a formula for every term `U_(n+1)`.
Lagrange interpolation gives the initial moments and the root equation gives their recurrence.
This argument works in arbitrary characteristic and allows a simple zero root.
Over a field of characteristic zero, if `1 ≤ r` and the characteristic polynomial instead
has one double root and `r - 1` distinct simple roots, first-order Hermite interpolation gives
its double-root contribution. The factorization hypothesis includes the case of a double root at
zero, and the proof uses no division by that root.

## References

* Sadjia Abbad and Hacène Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences
  Linked with Some Classical Sequences*, INTEGERS 25 (2025), Article A38, pp. 1–20,
  Theorem 1(i), pp. 3–4 (the r-Fibonacci formula). The paper cites L. Cerlienco, M. Mignotte
  and F. Piras, *Suites récurrentes linéaires, propriétés algébriques et arithmétiques*,
  L'Enseignement Mathématique (2) 33 (1987), pp. 67–108, for the power-sum representation.
* The moment recurrence follows the method of `rootMoment_recurrence` in
  `MathlibExt.NumberTheory.RFibonacciPolynomialNegRFibonacciEqSumRoots`, for a different
  characteristic polynomial. The proof uses Mathlib's `Lagrange.coeff_eq_sum` in place of
  the paper's Vandermonde determinant calculation.
* Theorem 1(ii), p. 3 (proof, pp. 4–5), in Abbad and Belbachir gives the double-root formula.
  https://zenodo.org/records/15283706/files/z38.pdf?download=1
  Here `rFibonacciPolynomial_eq_of_double_root` uses algebraic Hermite interpolation instead of
  coalescing roots by a limit, then applies the moment induction of
  `rFibonacciPolynomial_eq_sum_roots` above.
-/

namespace MetaMathlibExt

open Polynomial

/-- **Binet formula for the $r$-Fibonacci polynomials (distinct zeros).** Let $K$ be a field, let
$r \ge 1$ be a natural number and let $x, y \in K$. Suppose that
$t^{r+1} - x t^r - y = \prod_{k=0}^{r} (t - \alpha_k)$ in $K[t]$, where
$\alpha_0, \dots, \alpha_r \in K$ are pairwise distinct. Then for every $n \ge 0$ the
$r$-Fibonacci polynomials $U^{(r)}_n(x, y)$ satisfy
$$U^{(r)}_{n+1}(x, y) = \sum_{k=0}^{r} \frac{\alpha_k^{n+1}}{(r+1) \alpha_k - r x}.$$

The paper's hypothesis $y \ne -\frac{1}{r} \left( \frac{rx}{r+1} \right)^{r+1}$ is replaced by the
distinctness of the zeros it is meant to guarantee (it does not exclude the multiple zero $0$
when $y = 0$, $r \ge 2$).

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 1 (`integers-2025-A38-thm-1`). -/
public theorem rFibonacciPolynomial_eq_sum_roots {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (x y : K) (α : Fin (r + 1) → K) (hα : Function.Injective α)
    (hP : (Polynomial.X ^ (r + 1) - Polynomial.C x * Polynomial.X ^ r - Polynomial.C y
      : Polynomial K) = ∏ k, (Polynomial.X - Polynomial.C (α k))) (n : ℕ) :
    rFibonacciPolynomial r x y (n + 1)
      = ∑ k, α k ^ (n + 1) / ((r + 1) * α k - r * x) := by
  classical
  have hnodal : (X ^ (r + 1) - C x * X ^ r - C y : K[X]) = Lagrange.nodal Finset.univ α := hP
  let d (k : Fin (r + 1)) : K := ∏ j ∈ Finset.univ.erase k, (α k - α j)
  let moment (m : ℕ) : K := ∑ k, α k ^ m / d k
  have hroot (k : Fin (r + 1)) : α k ^ (r + 1) = x * α k ^ r + y := by
    have h := Lagrange.eval_nodal_at_node (s := Finset.univ) (v := α) (Finset.mem_univ k)
    rw [← hnodal] at h
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h
    have h' : α k ^ (r + 1) - x * α k ^ r = y := sub_eq_zero.mp h
    rw [sub_eq_iff_eq_add] at h'
    exact h'.trans (add_comm _ _)
  have hmoment (m : ℕ) : moment (m + (r + 1)) = x * moment (m + r) + y * moment m := by
    simp only [moment, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add (α k) m (r + 1), pow_add (α k) m r, hroot k]
    ring
  -- Using a truncated index includes the zero moments below degree `r`.
  have hmatch (j : ℕ) : moment j = rFibonacciPolynomial r x y (j + 1 - r) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j ≤ r
      · have hcoeff := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn
          (P := (X : K[X]) ^ j) (by
            simpa only [degree_X_pow, Finset.card_univ, Fintype.card_fin, Nat.cast_withBot,
              WithBot.coe_lt_coe] using Nat.lt_succ_of_le hj)
        have hm : moment j = ((X : K[X]) ^ j).coeff r := by
          simpa only [moment, d, eval_pow, eval_X, Finset.card_univ, Fintype.card_fin,
            Nat.add_sub_cancel] using hcoeff.symm
        rw [hm, coeff_X_pow]
        by_cases he : r = j
        · subst j
          rw [show r + 1 - r = 0 + 1 by omega, rFibonacciPolynomial_succ_of_lt x y (by omega)]
          simp
        · rw [show j + 1 - r = 0 by omega, rFibonacciPolynomial_zero, ite_eq_right he]
      · let m := j - (r + 1)
        have hj' : j = m + (r + 1) := by omega
        rw [hj', hmoment, ih (m + r) (by omega), ih m (by omega)]
        rw [show m + r + 1 - r = m + 1 by omega,
          show m + (r + 1) + 1 - r = (m + 1) + 1 by omega]
        by_cases h : m + 1 < r
        · rw [rFibonacciPolynomial_succ_of_lt x y h,
            rFibonacciPolynomial_succ_of_lt x y (by omega : m < r),
            show m + 1 - r = 0 by omega, rFibonacciPolynomial_zero, mul_zero, add_zero, pow_succ']
        · rw [rFibonacciPolynomial_succ_of_le x y (Nat.le_of_not_gt h)]
  have hweight (k : Fin (r + 1)) :
      d k = α k ^ (r - 1) * (((r : K) + 1) * α k - r * x) := by
    have h := Lagrange.eval_nodal_derivative_eval_node_eq (s := Finset.univ) (v := α)
      (Finset.mem_univ k)
    rw [← hnodal, Lagrange.eval_nodal] at h
    rw [← show _ = d k from h]
    simp only [derivative_sub, derivative_X_pow_succ, derivative_C_mul_X_pow, derivative_C,
      sub_zero, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    have hp : α k ^ r = α k ^ (r - 1) * α k := by
      simpa only [Nat.sub_add_cancel hr] using pow_succ (α k) (r - 1)
    rw [hp]
    ring
  calc
    rFibonacciPolynomial r x y (n + 1) = moment (n + r) := by
      simpa only [show n + r + 1 - r = n + 1 by omega] using (hmatch (n + r)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hweight]
      by_cases hk : α k = 0
      · rw [hk, zero_pow (by omega : n + r ≠ 0), zero_pow (Nat.succ_ne_zero n)]
        simp only [zero_div]
      · rw [show n + r = (r - 1) + (n + 1) by omega, pow_add,
          mul_div_mul_left _ _ (pow_ne_zero _ hk)]

/- Remove the polynomial carrying the value and slope at the double node. After division by
its square factor, ordinary Lagrange interpolation recovers the remaining top coefficient. -/
private theorem coeff_eq_of_double_node {K ι : Type*} [Field K]
    (s : Finset ι) (α : K) (β : ι → K) (hβ : Set.InjOn β s)
    (hβα : ∀ i ∈ s, β i ≠ α) {f : K[X]} (hf : f.natDegree ≤ s.card + 1) :
    let A : K[X] := X - C α
    let Q := Lagrange.nodal s β
    f.coeff (s.card + 1) =
      (f.derivative.eval α - f.eval α * (Q.derivative.eval α / Q.eval α)) / Q.eval α +
        ∑ i ∈ s, f.eval (β i) / (A ^ 2 * Q).derivative.eval (β i) := by
  classical
  intro A Q
  let u := f.eval α / Q.eval α
  let v := (f.derivative.eval α - f.eval α * (Q.derivative.eval α / Q.eval α)) / Q.eval α
  let H := (C u + C v * A) * Q
  have hq : Q.eval α ≠ 0 := Lagrange.eval_nodal_not_at_node fun i hi => (hβα i hi).symm
  have hA : A.Monic := monic_X_sub_C α
  have hQ : Q.Monic := Lagrange.nodal_monic
  have hdA : A.natDegree = 1 := natDegree_X_sub_C α
  have hdQ : Q.natDegree = s.card := Lagrange.natDegree_nodal
  have hdAQ : (A * Q).natDegree = s.card + 1 := by
    rw [hA.natDegree_mul hQ, hdA, hdQ, Nat.add_comm]
  have hAα : A.eval α = 0 := by simp [A]
  have hA' : A.derivative = 1 := by simp [A]
  have hHα : H.eval α = f.eval α := by
    simp only [H, eval_mul, eval_add, eval_C, hAα, mul_zero, add_zero, u]
    exact div_mul_cancel₀ _ hq
  have hH'α : H.derivative.eval α = f.derivative.eval α := by
    simp only [H, derivative_mul, derivative_add, derivative_C, zero_mul,
      zero_add, hA', mul_one, eval_add, eval_mul, eval_C, hAα, mul_zero, add_zero, u, v]
    field_simp
    ring
  have hHβ (i : ι) (hi : i ∈ s) : H.eval (β i) = 0 := by
    simp only [H, eval_mul, show Q.eval (β i) = 0 from Lagrange.eval_nodal_at_node hi, mul_zero]
  have hHform : H = C u * Q + C v * (A * Q) := by simp only [H, add_mul, mul_assoc]
  have hH : H.natDegree ≤ s.card + 1 := by
    rw [hHform]
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by omega)) ((natDegree_C_mul_le _ _).trans hdAQ.le))
  have hcH : H.coeff (s.card + 1) = v := by
    rw [hHform, coeff_add, coeff_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega :
        Q.natDegree < s.card + 1), ← hdAQ, coeff_natDegree, (hA.mul hQ).leadingCoeff,
      mul_zero, zero_add, mul_one]
  obtain ⟨g₁, hg₁⟩ : A ∣ f - H := dvd_iff_isRoot.mpr (by
    change (f - H).eval α = 0
    rw [eval_sub, hHα, sub_self])
  obtain ⟨g, hg⟩ : A ∣ g₁ := dvd_iff_isRoot.mpr (by
    change g₁.eval α = 0
    have h := congrArg (fun p : K[X] => p.derivative.eval α) hg₁
    simpa only [derivative_sub, eval_sub, hH'α, sub_self, derivative_mul, hA', one_mul,
      eval_add, eval_mul, hAα, zero_mul, add_zero] using h.symm)
  have hfg : f - H = A ^ 2 * g := by rw [hg₁, hg, pow_two, mul_assoc]
  have hβg (i : ι) (hi : i ∈ s) : f.eval (β i) = (β i - α) ^ 2 * g.eval (β i) := by
    simpa only [eval_sub, hHβ i hi, sub_zero, eval_mul, eval_pow, A, eval_X, eval_C] using
      congrArg (fun p : K[X] => p.eval (β i)) hfg
  have hweight (i : ι) (hi : i ∈ s) : (A ^ 2 * Q).derivative.eval (β i) =
      (β i - α) ^ 2 * ∏ j ∈ s.erase i, (β i - β j) := by
    simp only [derivative_mul, eval_add, eval_mul,
      show Q.eval (β i) = 0 from Lagrange.eval_nodal_at_node hi, mul_zero, zero_add, eval_pow,
      A, eval_sub, eval_X, eval_C,
      show Q.derivative.eval (β i) = _ from Lagrange.eval_nodal_derivative_eval_node_eq hi,
      Lagrange.eval_nodal]
  have hsum : (A ^ 2 * g).coeff (s.card + 1) =
      ∑ i ∈ s, f.eval (β i) / (A ^ 2 * Q).derivative.eval (β i) := by
    have hweights : (∑ i ∈ s, f.eval (β i) / (A ^ 2 * Q).derivative.eval (β i)) =
        ∑ i ∈ s, g.eval (β i) / ∏ j ∈ s.erase i, (β i - β j) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hβg i hi, hweight i hi, mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr (hβα i hi)))]
    rw [hweights]
    by_cases hg0 : g = 0
    · simp [hg0]
    have hdA2 : (A ^ 2).natDegree = 2 := by rw [pow_two, hA.natDegree_mul hA, hdA]
    have hdeg : (f - H).natDegree ≤ s.card + 1 :=
      (natDegree_sub_le _ _).trans (max_le hf hH)
    rw [hfg, natDegree_mul ((hA.pow 2).ne_zero) hg0, hdA2] at hdeg
    have hgdeg : g.natDegree ≤ s.card - 1 := by omega
    have hglt : g.degree < (s.card : WithBot ℕ) := by
      exact (degree_le_of_natDegree_le hgdeg).trans_lt (by exact_mod_cast (by omega : _ < s.card))
    have hcA2 : (A ^ 2).coeff 2 = 1 := by
      nth_rewrite 2 [← hdA2]
      exact coeff_natDegree.trans (hA.pow 2).leadingCoeff
    rw [← Lagrange.coeff_eq_sum hβ hglt, show s.card + 1 = 2 + (s.card - 1) by omega,
      coeff_mul_add_eq_of_natDegree_le hdA2.le hgdeg, hcA2, one_mul]
  have hc := congrArg (fun p : K[X] => p.coeff (s.card + 1)) hfg
  simp only [coeff_sub, hcH, hsum] at hc
  exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)

/-- **Binet formula for the r-Fibonacci polynomials with one double zero.** Let $K$ be a field
of characteristic zero, let $r \ge 1$ be a natural number, and let $x, y, \alpha \in K$. Let
$\beta_1, \dots, \beta_{r-1} \in K$ be pairwise distinct and all different from $\alpha$, put
$\tilde P(t) = \prod_{k=1}^{r-1} (t - \beta_k)$, and suppose that
$t^{r+1} - x t^r - y = (t - \alpha)^2 \tilde P(t)$ as polynomials over $K$. Then for every
natural number $n$ the $r$-Fibonacci polynomial $U^{(r)}$ satisfies
$$
U^{(r)}_{n+1}(x, y) = \frac{\alpha^{n+r-1}}{\tilde P(\alpha)}
\Bigl((n + r) - \frac{\alpha \tilde P'(\alpha)}{\tilde P(\alpha)}\Bigr) +
\sum_{k=1}^{r-1} \frac{\beta_k^{n+1}}{(r+1)\beta_k - r x}.
$$

The paper's hypothesis $y = -\frac{1}{r}\bigl(\frac{rx}{r+1}\bigr)^{r+1}$ (which makes
$\alpha = rx/(r+1)$ the double zero) is replaced by the factorization it yields.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 1 (`integers-2025-A38-thm-1`). -/
public theorem rFibonacciPolynomial_eq_of_double_root {K : Type*} [Field K]
    [CharZero K] {r : ℕ} (hr : 1 ≤ r) (x y α : K) (β : Fin (r - 1) → K)
    (hβ : Function.Injective β) (hβα : ∀ k, β k ≠ α)
    (hP : (Polynomial.X ^ (r + 1) - Polynomial.C x * Polynomial.X ^ r - Polynomial.C y
      : Polynomial K) = (Polynomial.X - Polynomial.C α) ^ 2 *
        ∏ k, (Polynomial.X - Polynomial.C (β k))) (n : ℕ) :
    rFibonacciPolynomial r x y (n + 1)
      = α ^ (n + r - 1) / (∏ k, (Polynomial.X - Polynomial.C (β k))).eval α *
          ((n + r : K) - α * (Polynomial.derivative
              (∏ k, (Polynomial.X - Polynomial.C (β k)))).eval α /
            (∏ k, (Polynomial.X - Polynomial.C (β k))).eval α)
        + ∑ k, β k ^ (n + 1) / ((r + 1) * β k - r * x) := by
  classical
  let P : K[X] := X ^ (r + 1) - C x * X ^ r - C y
  let A : K[X] := X - C α
  let Q := Lagrange.nodal Finset.univ β
  have hPQ : P = A ^ 2 * Q := hP
  let L : K[X] →ₗ[K] K :=
    (Q.eval α)⁻¹ • ((leval α).comp derivative - (Q.derivative.eval α / Q.eval α) • leval α) +
      ∑ i, (P.derivative.eval (β i))⁻¹ • leval (β i)
  have hL (f : K[X]) : L f =
      (f.derivative.eval α - f.eval α * (Q.derivative.eval α / Q.eval α)) / Q.eval α +
        ∑ i, f.eval (β i) / P.derivative.eval (β i) := by
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.sum_apply, leval, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hcoeff {f : K[X]} (hf : f.natDegree ≤ r) : L f = f.coeff r := by
    have hcard : (Finset.univ : Finset (Fin (r - 1))).card + 1 = r := by
      simp [Nat.sub_add_cancel hr]
    rw [hL, hPQ, ← congrArg (fun k => f.coeff k) hcard]
    exact (coeff_eq_of_double_node _ α β hβ.injOn (fun i _ => hβα i) (hf.trans hcard.ge)).symm
  have hPα : P.eval α = 0 := by simp [hPQ, A]
  have hP'α : P.derivative.eval α = 0 := by
    simp [hPQ, A, pow_two, derivative_mul]
  have hPβ (i : Fin (r - 1)) : P.eval (β i) = 0 := by
    rw [hPQ, eval_mul]
    exact mul_eq_zero_of_right _ (Lagrange.eval_nodal_at_node (Finset.mem_univ i))
  have hLmul (f : K[X]) : L (f * P) = 0 := by
    simp [hL, derivative_mul, hPα, hP'α, hPβ]
  let moment (j : ℕ) : K := L ((X : K[X]) ^ j)
  have hmoment (m : ℕ) : moment (m + (r + 1)) = x * moment (m + r) + y * moment m := by
    have h : (X : K[X]) ^ (m + (r + 1)) = x • X ^ (m + r) + y • X ^ m + X ^ m * P := by
      simp only [smul_eq_C_mul, P, pow_add]
      ring
    simpa only [moment, map_add, map_smul, smul_eq_mul, hLmul, add_zero] using congrArg L h
  have hmatch (j : ℕ) : moment j = rFibonacciPolynomial r x y (j + 1 - r) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j ≤ r
      · change L ((X : K[X]) ^ j) = _
        rw [hcoeff (by simpa only [natDegree_X_pow] using hj), coeff_X_pow]
        by_cases he : r = j
        · subst j
          rw [show r + 1 - r = 0 + 1 by omega, rFibonacciPolynomial_succ_of_lt x y (by omega)]
          simp
        · rw [show j + 1 - r = 0 by omega, rFibonacciPolynomial_zero, ite_eq_right he]
      · let m := j - (r + 1)
        rw [show j = m + (r + 1) by omega, hmoment, ih (m + r) (by omega), ih m (by omega)]
        rw [show m + r + 1 - r = m + 1 by omega,
          show m + (r + 1) + 1 - r = (m + 1) + 1 by omega]
        by_cases h : m + 1 < r
        · rw [rFibonacciPolynomial_succ_of_lt x y h,
            rFibonacciPolynomial_succ_of_lt x y (by omega : m < r),
            show m + 1 - r = 0 by omega, rFibonacciPolynomial_zero, mul_zero, add_zero, pow_succ']
        · rw [rFibonacciPolynomial_succ_of_le x y (Nat.le_of_not_gt h)]
  have hweight (i : Fin (r - 1)) :
      P.derivative.eval (β i) = β i ^ (r - 1) * (((r : K) + 1) * β i - r * x) := by
    simp only [P, derivative_sub, derivative_X_pow_succ, derivative_C_mul_X_pow, derivative_C,
      sub_zero, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    rw [show β i ^ r = β i ^ (r - 1) * β i by
      simpa only [Nat.sub_add_cancel hr] using pow_succ (β i) (r - 1)]
    ring
  calc
    rFibonacciPolynomial r x y (n + 1) = moment (n + r) := by
      simpa only [show n + r + 1 - r = n + 1 by omega] using (hmatch (n + r)).symm
    _ = _ := by
      simp only [moment, hL, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, Nat.cast_add]
      congr 1
      · change _ = α ^ (n + r - 1) / Q.eval α * ((n + r : K) - α * Q.derivative.eval α / Q.eval α)
        rw [show α ^ (n + r) = α ^ (n + r - 1) * α by
          simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n + r)] using pow_succ α (n + r - 1)]
        ring
      · apply Finset.sum_congr rfl
        intro i _
        rw [hweight]
        by_cases hi : β i = 0
        · rw [hi, zero_pow (by omega : n + r ≠ 0), zero_pow (Nat.succ_ne_zero n)]
          simp only [zero_div]
        · rw [show n + r = (r - 1) + (n + 1) by omega, pow_add,
            mul_div_mul_left _ _ (pow_ne_zero _ hi)]

end MetaMathlibExt
