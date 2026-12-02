/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.CRecursiveModModRepresentation

/-!
# Double remainders with a positive free term

For a sequence of natural numbers with the stated div-mod representation and a proper
rational generating function $A/B$ with $A\ne 0$ and $B(0)=1$, a positive leading
coefficient $\alpha$ of $B$ gives an integer double-remainder formula for
$\alpha(t_n+1)$, for all $n\ge 1$ in a suitable base.

## References

* M. Prunescu and J. M. Shunia, *On Modular Representations of C-Recursive Integer Sequences*,
  Journal of Integer Sequences 28 (2025), Article 25.5.3, pp. 1–10, Theorem 8 (positive free
  term, p. 5) and Corollary 9 (p. 6).
* The proof specializes `exists_mod_mod_representation_sign` in `CRecursiveModModRepresentation`,
  as in the analogous negative case `exists_mod_mod_representation_of_neg_free_term`
  in `CRecursiveModModNegative`.
-/

namespace MetaMathlibExt

/--
**A zero-numerator counterexample to the positive free-term identity.** Let $t_n=0$ for
all $n$, $A=0$ and $B(X)=1+X$, with $t_n$ natural and $A,B$ over the integers. At $n=1$,
for every natural base $r$, the two sides of
$\tilde B(0)(t_n+1) = ((-P_r(n)) \bmod \tilde B(r^n)) \bmod r^n$ are unequal.
Here $\tilde A,\tilde B$ are the reversed polynomials,
$P_r(n)=r^{n^2}r^{n(d-k)}\tilde A(r^n)$ with $k=A.\mathrm{natDegree}$ and
$d=B.\mathrm{natDegree}$, and remainders are integer remainders with $a\bmod 0=a$.
-/
public lemma mod_mod_of_pos_free_term_zero_numerator_counterexample (r : ℕ) :
    let t : ℕ → ℕ := fun _ => 0
    let A : Polynomial ℤ := 0
    let B : Polynomial ℤ := 1 + Polynomial.X
    let n : ℕ := 1
    B.reverse.coeff 0 * ((t n : ℤ) + 1) ≠
      (-((r : ℤ) ^ (n ^ 2) * (r : ℤ) ^ (n * (B.natDegree - A.natDegree)) *
          A.reverse.eval ((r : ℤ) ^ n))) % B.reverse.eval ((r : ℤ) ^ n) % (r : ℤ) ^ n := by
  have hα : (1 + Polynomial.X : Polynomial ℤ).reverse.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_reverse, add_comm, ← Polynomial.C_1]
    exact Polynomial.leadingCoeff_X_add_C 1
  simp [hα]

/--
**Mod-mod representation of C-recursive sequences, positive free term.** Let
$t_0, t_1, t_2, \dots$ be natural numbers, let $c$ be a natural number, and let $A$ and $B$ be
polynomials with integer coefficients such that $A \ne 0$, $B(0) = 1$ and
$k = \deg A < d = \deg B$. Suppose that $\bigl(\sum_{n \ge 0} t_n z^n\bigr) B(z) = A(z)$ as
formal power series. Let $\tilde A(x) = x^k A(1/x)$ and $\tilde B(x) = x^d B(1/x)$ be the
reversed polynomials, let $\alpha$ be the constant term of $\tilde B$, that is, the leading
coefficient of $B$, and for an integer $x$ put $P_x(n) = x^{n^2} x^{n(d-k)} \tilde A(x^n)$. For
integers $X$ and $M \ne 0$, write $X \bmod M$ for the remainder of $X$ modulo $M$ in
$\{0, 1, \dots, |M| - 1\}$, and set $X \bmod 0 = X$. Suppose that for every $n \ge 1$,

$$t_n = \bigl\lfloor P_c(n) / \tilde B(c^n) \bigr\rfloor \bmod c^n,$$

where the quotient is taken in $\mathbb{Q}$ and is $0$ when $\tilde B(c^n) = 0$. If $\alpha > 0$,
then there is a natural number $r$ such that for every $n \ge 1$,

$$\alpha \, (t_n + 1) = \bigl( (-P_r(n)) \bmod \tilde B(r^n) \bigr) \bmod r^n.$$

The hypothesis $A \ne 0$ is needed: with $t_n=0$ for all $n$, $A=0$ and $B(z)=1+z$, the two sides
at $n=1$ are $1$ and $0$, respectively, for every base $r$. See
`mod_mod_of_pos_free_term_zero_numerator_counterexample` for the inequality.

Source: M. Prunescu and J. M. Shunia, *On Modular Representations of C-Recursive Integer Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.3, Theorem 8, positive free term.
-/
public theorem exists_mod_mod_representation_of_pos_free_term
    (t : ℕ → ℕ) (A B : Polynomial ℤ) (c : ℕ)
    (hB0 : B.coeff 0 = 1) (hAB : A.natDegree < B.natDegree) (hA : A ≠ 0)
    (hgf : PowerSeries.mk (fun n => (t n : ℤ)) * (B : PowerSeries ℤ) = (A : PowerSeries ℤ))
    (hrep : ∀ n, 1 ≤ n →
      (t n : ℤ) = ⌊((c : ℚ) ^ (n ^ 2) * (c : ℚ) ^ (n * (B.natDegree - A.natDegree)) *
          A.reverse.eval ((c : ℤ) ^ n)) / B.reverse.eval ((c : ℤ) ^ n)⌋ % (c : ℤ) ^ n)
    (hα : 0 < B.reverse.coeff 0) :
    ∃ r : ℕ, ∀ n, 1 ≤ n →
      B.reverse.coeff 0 * ((t n : ℤ) + 1) =
        (-((r : ℤ) ^ (n ^ 2) * (r : ℤ) ^ (n * (B.natDegree - A.natDegree)) *
            A.reverse.eval ((r : ℤ) ^ n))) % B.reverse.eval ((r : ℤ) ^ n) % (r : ℤ) ^ n := by
  obtain ⟨r, _, hr⟩ := exists_mod_mod_representation_sign t A B c hB0 hAB hA hgf hrep
  refine ⟨r, fun n hn => ?_⟩
  have hαq : 0 < (B.reverse.coeff 0 : ℚ) := by exact_mod_cast hα
  have hoffset : ((-1 : ℚ) - 1) / 2 = -1 := by norm_num
  have hrn := hr n hn
  rw [Int.sign_eq_one_of_pos hα] at hrn
  simp only [Int.cast_one, neg_one_mul, abs_of_pos hαq, one_div_mul_eq_div, hoffset,
    neg_add_eq_sub] at hrn
  have hmul := (eq_div_iff hαq.ne').mp (eq_sub_iff_add_eq.mp hrn)
  rw [mul_comm]
  exact_mod_cast hmul

end MetaMathlibExt
