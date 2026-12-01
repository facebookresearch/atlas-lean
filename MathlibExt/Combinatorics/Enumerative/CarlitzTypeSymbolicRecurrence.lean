/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomials
import Mathlib.Algebra.Group.ForwardDiff
import MathlibExt.Combinatorics.Enumerative.CarlitzBetaClosedForms

/-!
# Symbolic recurrence for Carlitz-type sequences

For real `q > 0` with `q ≠ 1`, suppose a Carlitz-type sequence `T` has coefficients `a k` with
`[k + r]_q * a k = P(k)` for a real polynomial `P` and a natural number `r`. The alternating sum
for `q^r * T n 1 - T n 0` is proportional to the `n`-th forward difference of `P` at zero, so
it vanishes when `P.natDegree < n`. Expanding `T n 1` in the values at zero gives the recurrence.
The product condition includes `r = 0`, in which case `P(0) = 0` and `a 0` is unrestricted.

## References

* Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
  Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, pp. 1–29,
  Theorem 2.5 (statement p. 11, proof pp. 11–12), Theorem 2.1 (pp. 5–8) and Eq. (1.3) (p. 3).
  https://math.colgate.edu/~integers/aa85/aa85.pdf
* `MathlibExt.Combinatorics.Enumerative.CarlitzBetaClosedForms` supplies the binomial expansion
  `MetaMathlibExt.IsCarlitzTypeWith.sum_choose_eval_zero`.
-/

namespace MetaMathlibExt

open Finset fwdDiff

/-- **Symbolic recurrence for Carlitz-type sequences.** Let $q > 0$ with $q \ne 1$, write
$[x] = (q^x - 1)/(q - 1)$, let $r$ be a natural number, let $P$ be a real polynomial and let
$(a_k)$ be a real sequence with $[k + r]\, a_k = P(k)$ for every natural number $k$. If $(T_n)$ is
a Carlitz-type sequence with associated sequence $(a_k)$ and $t_n = T_n(0)$, then for every natural
number $n$ greater than the degree of $P$ (taken to be $0$ when $P = 0$),
$q^r \sum_{j=0}^{n} \binom{n}{j} q^j t_j = t_n$, which in umbral notation reads
$q^r (q t + 1)^n = t^n$.

The hypothesis $[k + r]\, a_k = P(k)$ encodes $a_k = P(k)/[k + r]$; for $r = 0$ it forces
$P(0) = 0$ and leaves $a_0$ free.

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Theorem 2.5
(`integers-2026-A85-thm-2-5`). -/
public theorem carlitzType_symbolic_recurrence (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (r : ℕ) (P : Polynomial ℝ) (a : ℕ → ℝ)
    (ha : ∀ k : ℕ, qBracket q ((k + r : ℕ) : ℝ) * a k = P.eval (k : ℝ))
    (T : ℕ → ℝ → ℝ) (hT : IsCarlitzTypeWith q T a) (n : ℕ) (hn : P.natDegree < n) :
    q ^ r * ∑ j ∈ range (n + 1), (n.choose j : ℝ) * q ^ j * T j 0 = T n 0 := by
  have hzero : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
      P.eval (k : ℝ) = 0 := by
    have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P) hn) (0 : ℝ)
    simpa [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul] using h
  have hcoeff (k : ℕ) : (q ^ (k + r) - 1) * a k = (q - 1) * P.eval (k : ℝ) := by
    rw [← ha k, qBracket, Real.rpow_natCast]
    field_simp [sub_ne_zero.mpr hq1]
  have hdiff : q ^ r * T n 1 - T n 0 = 0 := by
    calc
      _ = ((q - 1) ^ n)⁻¹ * ((q - 1) * ∑ k ∈ range (n + 1),
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * P.eval (k : ℝ)) := by
        rw [hT n 1, hT n 0, mul_left_comm (q ^ r), ← mul_sub]
        congr 1
        rw [mul_sum, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [mul_one, mul_zero, Real.rpow_zero, Real.rpow_natCast]
        have hk := hcoeff k
        rw [pow_add] at hk
        linear_combination ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) * hk
      _ = 0 := by rw [hzero, mul_zero, mul_zero]
  rw [hT.sum_choose_eval_zero hq0 n 1, qBracket_one hq1] at hdiff
  simpa only [one_pow, mul_one, Real.rpow_natCast, mul_right_comm, sub_eq_zero] using hdiff

end MetaMathlibExt
