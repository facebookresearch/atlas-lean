/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolution
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite additive convolution and the inverse-Φ inequality in degree 2

For a natural number $n$, the finite additive convolution $p \boxplus_n q$ of two polynomials
weighs the products of their coefficients by ratios of factorials. For a real polynomial $p$,
$\Phi(p)$ is $\infty$ when $p$ has a repeated real root, and otherwise the sum, over the real
roots $\lambda$ of $p$, of the squares of $\sum_{\mu \ne \lambda} 1 / (\lambda - \mu)$, where
$\mu$ ranges over the other real roots. For monic polynomials $p$ and $q$ of degree $n$ with $n$
real roots each, counted with multiplicity, the finite free Stam inequality of Garza Vargas,
Srivastava and Stier reads $1 / \Phi(p) + 1 / \Phi(q) \le 1 / \Phi(p \boxplus_n q)$. This module
proves it for $n = 2$.

## Main definitions

* `finiteAdditiveConvolution n p q`: the finite additive convolution $p \boxplus_n q$.
* `Phi p`: the quantity $\Phi(p)$ of a real polynomial, in the extended nonnegative reals.
* `FourProp p q n`: the inequality for given $p$, $q$ and $n$, under its hypotheses.
* `fourPropTwo`: the inequality for all real $p$ and $q$ in degree 2.

## Main results

* `fourPropTwo_holds`: the inequality holds in degree 2.

## Implementation notes

`finiteAdditiveConvolution` is the same formula as `Polynomial.finiteFreeAdditiveConvolution`
(`finiteAdditiveConvolution_eq_finiteFreeAdditiveConvolution`). For monic quadratics with real
roots $a, b$ and $c, d$, the convolution is monic with real roots whose squared gap is
$(a - b)^2 + (c - d)^2$ (`finiteAdditiveConvolution_two` gives its coefficients), while
$1 / \Phi$ of a monic quadratic with real roots $a, b$ is $(a - b)^2 / 2$
(`one_div_Phi_eq_of_roots_eq`). So for such quadratics the inequality is an equality
(`one_div_Phi_finiteAdditiveConvolution_two`).

## References

* M. Abouzaid, A. J. Blumberg, M. Hairer, J. Kileel, T. G. Kolda, P. D. Nelson, D. Spielman,
  N. Srivastava, R. Ward, S. Weinberger and L. Williams, *First Proof*,
  [arXiv:2602.05192v2](https://arxiv.org/abs/2602.05192v2) (2026, unrefereed): Section 2,
  Question 4 (p. 5), which defines $p \boxplus_n q$ and $\Phi_n$; and Appendix B.4,
  J. Garza Vargas, N. Srivastava and Z. Stier, *The finite free Stam inequality*, Theorem B.1
  (p. 33).
-/

namespace MathlibExt.Algebra.FiniteAdditiveConvolution

open Polynomial

variable {F : Type} [Field F]

@[expose] public section

/-- **Finite additive convolution of polynomials.** For a natural number $n$ and polynomials
$p, q$ over a field $F$ of characteristic zero, let $a_i$ be the coefficient of $X^{n-i}$ in $p$
and $b_j$ that of $X^{n-j}$ in $q$. Then
$$p \boxplus_n q = \sum_{k=0}^{n} c_k X^{n-k}, \qquad
c_k = \sum_{i + j = k} \frac{(n-i)!\,(n-j)!}{n!\,(n-k)!}\, a_i b_j.$$
The inputs need not be monic, and their coefficients of $X^m$ for $m > n$ are not used.

Source: M. Abouzaid et al., *First Proof*, arXiv:2602.05192v2 (2026), Section 2, Question 4
(p. 5), which defines $p \boxplus_n q$ by this formula for monic polynomials $p$ and $q$ of
degree $n$. -/
@[nolint unusedArguments]
noncomputable def finiteAdditiveConvolution [CharZero F]
    (n : ℕ) (p q : Polynomial F) : Polynomial F :=
  let c := fun k => ∑ ij ∈ Finset.antidiagonal (k : ℕ),
      ((Nat.factorial (n - ij.1)) * (Nat.factorial (n - ij.2)) : F) /
        ((Nat.factorial n) * (Nat.factorial (n - k)) : F) * p.coeff (n - ij.1) *
        q.coeff (n - ij.2)
  ∑ k ∈ Finset.range (n + 1), c k • X ^ (n - k)

local notation p " (⊞_" n ")" q:65 => finiteAdditiveConvolution n p q

/-- **The functional Φ of a real polynomial.** For a real polynomial $p$, let $\lambda$ and $\mu$
range over its distinct real roots. If no real root of $p$ is repeated, then
$$\Phi(p) = \sum_{\lambda} \Bigl(\sum_{\mu \ne \lambda} \frac{1}{\lambda - \mu}\Bigr)^2,$$
a nonnegative real number, read as an extended nonnegative real; if some real root of $p$ is
repeated, then $\Phi(p) = \infty$. Roots that are not real play no part, and the zero
polynomial counts as having no roots, so $\Phi(0) = 0$.

Source: M. Abouzaid et al., *First Proof*, arXiv:2602.05192v2 (2026), Section 2, Question 4
(p. 5), which defines $\Phi_n(p)$ for a monic polynomial $p(x) = \prod_{i \le n} (x - \lambda_i)$
as $\sum_{i \le n} \bigl(\sum_{j \ne i} 1 / (\lambda_i - \lambda_j)\bigr)^2$, and as $\infty$
when $p$ has a multiple root; Appendix B.4 (p. 34) calls $\Phi_n(p)$ the finite free Fisher
information of a real-rooted $p$. -/
noncomputable def Phi (p : Polynomial ℝ) : ENNReal :=
  if p.roots.Nodup then
    let roots := p.roots.toFinset
    (∑ i ∈ roots, (∑ j ∈ roots.erase i, 1 / (i - j)) ^ 2).toNNReal
  else
    ⊤

/-- **Inverse-Φ inequality for the finite additive convolution.** For real polynomials $p, q$
and a natural number $n$, this is the statement that if $p$ and $q$ are monic of degree $n$ and
each has $n$ real roots counted with multiplicity, then
$$\frac{1}{\Phi(p)} + \frac{1}{\Phi(q)} \le \frac{1}{\Phi(p \boxplus_n q)},$$
read in the extended nonnegative reals, where $1/0 = \infty$ and $1/\infty = 0$.

Source: M. Abouzaid et al., *First Proof*, arXiv:2602.05192v2 (2026), Section 2, Question 4
(p. 5), which asks whether this inequality holds for all monic real-rooted polynomials $p$ and
$q$ of degree $n$. -/
def FourProp (p q : Polynomial ℝ) (n : ℕ) : Prop :=
  p.degree = n → p.roots.card = n → q.degree = n → q.roots.card = n →
    p.Monic → q.Monic → 1 / Phi p + 1 / Phi q ≤ 1 / Phi (p (⊞_n) q)

/-- **Inverse-Φ inequality for the finite additive convolution in degree 2.** This is the
statement that for all real polynomials $p$ and $q$ that are monic of degree 2 and each have two
real roots counted with multiplicity,
$1 / \Phi(p) + 1 / \Phi(q) \le 1 / \Phi(p \boxplus_2 q)$, read in the extended nonnegative
reals, where $1/0 = \infty$ and $1/\infty = 0$.

Source: M. Abouzaid et al., *First Proof*, arXiv:2602.05192v2 (2026), Section 2, Question 4
(p. 5), the case $n = 2$. -/
def fourPropTwo : Prop :=
  ∀ (p q : Polynomial ℝ), FourProp p q 2

end

-- `finiteAdditiveConvolution` is the formula of `Polynomial.finiteFreeAdditiveConvolution`.
public theorem finiteAdditiveConvolution_eq_finiteFreeAdditiveConvolution [CharZero F] (n : ℕ)
    (p q : F[X]) :
    finiteAdditiveConvolution n p q = Polynomial.finiteFreeAdditiveConvolution n p q := by
  simp only [finiteAdditiveConvolution, Polynomial.finiteFreeAdditiveConvolution, smul_eq_C_mul]

-- The convolution in degree 2, coefficient by coefficient.
public theorem finiteAdditiveConvolution_two [CharZero F] (p q : F[X]) :
    finiteAdditiveConvolution 2 p q =
      C (p.coeff 2 * q.coeff 2) * X ^ 2 + C (p.coeff 2 * q.coeff 1 + p.coeff 1 * q.coeff 2) * X +
        C (p.coeff 2 * q.coeff 0 + p.coeff 1 * q.coeff 1 / 2 + p.coeff 0 * q.coeff 2) := by
  simp only [finiteAdditiveConvolution, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_C_mul]
  norm_num [Nat.factorial]
  rw [← C_mul, ← C_mul]
  congr 1
  ring

private theorem coeff_X_sub_C_mul_X_sub_C (a b : ℝ) :
    ((X - C a) * (X - C b)).coeff 2 = 1 ∧ ((X - C a) * (X - C b)).coeff 1 = -(a + b) ∧
      ((X - C a) * (X - C b)).coeff 0 = a * b := by
  have h : (X - C a) * (X - C b) = X ^ 2 + C (-(a + b)) * X + C (a * b) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [h]
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X, coeff_C, coeff_X_pow]

-- A monic real quadratic with two real roots is the product of its two linear factors.
private theorem exists_eq_X_sub_C_mul_X_sub_C {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = 2)
    (hr : p.roots.card = 2) :
    ∃ a b : ℝ, p.roots = {a, b} ∧ p = (X - C a) * (X - C b) := by
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hr
  refine ⟨a, b, hab, ?_⟩
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (by rw [hr, hd]), hab]
  simp

private theorem roots_X_sub_C_mul_X_sub_C (a b : ℝ) :
    ((X - C a) * (X - C b)).roots = {a, b} := by
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)), roots_X_sub_C,
    roots_X_sub_C]
  rfl

-- `1 / Φ` of a real polynomial whose real roots, with multiplicity, are `a` and `b`.
public theorem one_div_Phi_eq_of_roots_eq {p : ℝ[X]} {a b : ℝ} (h : p.roots = {a, b}) :
    1 / Phi p = ENNReal.ofReal ((a - b) ^ 2 / 2) := by
  unfold Phi
  rw [h]
  by_cases hab : a = b
  · subst hab
    have hnd : ¬ ({a, a} : Multiset ℝ).Nodup := by simp
    simp only [hnd, ↓reduceIte]
    simp
  · have hnd : ({a, b} : Multiset ℝ).Nodup := by simp [hab]
    have hfin : ({a, b} : Multiset ℝ).toFinset = {a, b} := by simp
    have hpos : 0 < 2 / (a - b) ^ 2 :=
      div_pos two_pos (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.mpr hab)).symm)
    simp only [hnd, ↓reduceIte]
    rw [hfin, Finset.sum_pair hab, Finset.erase_insert (by simpa using hab),
      Finset.erase_insert_of_ne hab, Finset.erase_singleton, insert_empty_eq,
      Finset.sum_singleton, Finset.sum_singleton, show b - a = -(a - b) by ring, div_neg, neg_sq,
      ← two_mul, div_pow, one_pow, mul_one_div]
    change 1 / ENNReal.ofReal (2 / (a - b) ^ 2) = _
    rw [one_div, ← ENNReal.ofReal_inv_of_pos hpos, inv_div]

-- For monic real quadratics with two real roots each, the inverse-Φ inequality is an equality.
public theorem one_div_Phi_finiteAdditiveConvolution_two {p q : ℝ[X]} (hp : p.Monic)
    (hpd : p.natDegree = 2) (hpr : p.roots.card = 2) (hq : q.Monic) (hqd : q.natDegree = 2)
    (hqr : q.roots.card = 2) :
    1 / Phi (finiteAdditiveConvolution 2 p q) = 1 / Phi p + 1 / Phi q := by
  obtain ⟨a, b, hpab, rfl⟩ := exists_eq_X_sub_C_mul_X_sub_C hp hpd hpr
  obtain ⟨c, d, hqcd, rfl⟩ := exists_eq_X_sub_C_mul_X_sub_C hq hqd hqr
  obtain ⟨hp2, hp1, hp0⟩ := coeff_X_sub_C_mul_X_sub_C a b
  obtain ⟨hq2, hq1, hq0⟩ := coeff_X_sub_C_mul_X_sub_C c d
  -- The roots of the convolution are `(S ± √D) / 2`.
  set D := (a - b) ^ 2 + (c - d) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  set S := a + b + (c + d) with hS
  set μ := (S + √D) / 2 with hμ
  set ν := (S - √D) / 2 with hν
  have hconv : finiteAdditiveConvolution 2 ((X - C a) * (X - C b)) ((X - C c) * (X - C d)) =
      (X - C μ) * (X - C ν) := by
    have hsum : μ + ν = S := by rw [hμ, hν]; ring
    have hprod : μ * ν = a * b + c * d + (a + b) * (c + d) / 2 := by
      rw [hμ, hν]
      nlinarith [Real.sq_sqrt hD0]
    have e : (X - C μ) * (X - C ν) = X ^ 2 - C (μ + ν) * X + C (μ * ν) := by
      simp only [map_add, map_mul]
      ring
    rw [finiteAdditiveConvolution_two, hp2, hp1, hp0, hq2, hq1, hq0, e, hsum, hprod, hS]
    simp only [div_eq_mul_inv, map_add, map_mul, map_neg, map_one]
    ring
  rw [hconv, one_div_Phi_eq_of_roots_eq (roots_X_sub_C_mul_X_sub_C μ ν),
    one_div_Phi_eq_of_roots_eq hpab, one_div_Phi_eq_of_roots_eq hqcd,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [show μ - ν = √D by rw [hμ, hν]; ring, Real.sq_sqrt hD0, hD]
  ring

/-- **Finite free Stam inequality in degree 2.** For real polynomials $p$ and $q$ that are monic
of degree 2 and each have two real roots counted with multiplicity,
$$\frac{1}{\Phi(p)} + \frac{1}{\Phi(q)} \le \frac{1}{\Phi(p \boxplus_2 q)},$$
read in the extended nonnegative reals, where $1/\infty = 0$: a polynomial with a double root
has $\Phi = \infty$ and contributes $0$.

Source: J. Garza Vargas, N. Srivastava and Z. Stier, *The finite free Stam inequality*,
Appendix B.4 of M. Abouzaid et al., *First Proof*, arXiv:2602.05192v2 (2026, unrefereed),
Theorem B.1 (p. 33), which states the inequality for monic real-rooted $p$ and $q$ of every
degree $n$; the proof here, for $n = 2$, is direct. -/
public theorem fourPropTwo_holds : fourPropTwo := by
  intro p q hpd hpr hqd hqr hp hq
  exact (one_div_Phi_finiteAdditiveConvolution_two hp (natDegree_eq_of_degree_eq_some hpd) hpr hq
    (natDegree_eq_of_degree_eq_some hqd) hqr).ge

end MathlibExt.Algebra.FiniteAdditiveConvolution
