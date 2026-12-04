/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RFibonacciPolynomialSum

/-!
# Geometrically weighted sums of r-Fibonacci polynomials

Over a field, for `1 ≤ r` and `1 - m * x - m ^ (r + 1) * y ≠ 0`, the sum of the first
`n` $r$-Fibonacci polynomials weighted by $m^{j-1}$ has a closed form in terms of the final
$r+1$ terms. This holds for every `n` and all field elements `m`, including zero: the proof
rescales the recurrence without dividing by `m`.

## References

* Sadjia Abbad and Hacène Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences
  Linked with Some Classical Sequences*, INTEGERS 25 (2025), Article A38, pp. 1–20,
  Section 4 and Theorem 4 (p. 11). https://math.colgate.edu/~integers/z38/z38.pdf
* Sadjia Abbad, Hacène Belbachir, and Benali Benzaghou, *Companion sequences associated to the
  r-Fibonacci sequence: algebraic and combinatorial properties*, Turkish Journal of Mathematics
  43 (2019), pp. 1095–1114, Theorem 4 (the unweighted sum cited in Corollary 2 of Article A38).
  https://journals.tubitak.gov.tr/math/vol43/iss3/4/
* To avoid the companion matrix, the proof specializes `sum_rFibonacciPolynomial` from
  `MathlibExt.NumberTheory.RFibonacciPolynomialSum` to the scaled recurrence from Section 4.
-/

namespace MetaMathlibExt

/-- **Geometrically weighted sum of $r$-Fibonacci polynomials.** Let $K$ be a field, let $r \ge 1$
be a natural number, let $x, y, m \in K$ with $1 - m x - m^{r+1} y \ne 0$, and write $U_j$ for
the $r$-Fibonacci polynomial $U^{(r)}_j(x, y)$. Then for every natural number $n$,
$$
\sum_{j=1}^{n} m^{j-1} U_j =
\frac{1 - m^n U_{n+1} - m^{r+1} y \sum_{j=1}^{r} m^{n-r+j-1} U_{n-r+j}}{1 - m x - m^{r+1} y},
$$
where the terms of the inner sum with $n - r + j \le 0$ are zero.

The paper takes $m$ a positive integer; here $m$ is any element of $K$.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 4 (`integers-2025-A38-thm-4`). -/
public theorem sum_pow_mul_rFibonacciPolynomial {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (x y m : K) (hP : 1 - m * x - m ^ (r + 1) * y ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, m ^ (j - 1) * rFibonacciPolynomial r x y j
      = (1 - m ^ n * rFibonacciPolynomial r x y (n + 1)
          - m ^ (r + 1) * y * ∑ j ∈ Finset.Icc 1 r,
              m ^ (n + j - r - 1) * rFibonacciPolynomial r x y (n + j - r))
        / (1 - m * x - m ^ (r + 1) * y) := by
  -- Scaling the two coefficients gives the recurrence for the geometrically weighted terms.
  have hscale (j : ℕ) :
      rFibonacciPolynomial r (m * x) (m ^ (r + 1) * y) j =
        m ^ (j - 1) * rFibonacciPolynomial r x y j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      obtain _ | k := j
      · simp only [rFibonacciPolynomial_zero, mul_zero]
      rw [Nat.add_sub_cancel]
      by_cases hk : k < r
      · rw [rFibonacciPolynomial_succ_of_lt _ _ hk, rFibonacciPolynomial_succ_of_lt _ _ hk,
          mul_pow]
      · have hrk : r ≤ k := Nat.le_of_not_gt hk
        rw [rFibonacciPolynomial_succ_of_le _ _ hrk, rFibonacciPolynomial_succ_of_le _ _ hrk,
          ih k (Nat.lt_succ_self k), ih (k - r) (by omega), mul_add]
        congr 1
        · have hm : m * m ^ (k - 1) = m ^ k := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
          calc
            _ = (m * m ^ (k - 1)) * (x * rFibonacciPolynomial r x y k) := by ac_rfl
            _ = _ := by rw [hm]
        · by_cases hz : k - r = 0
          · simp only [hz, rFibonacciPolynomial_zero, mul_zero]
          · have hm : m ^ (r + 1) * m ^ (k - r - 1) = m ^ k := by
              rw [← pow_add, show r + 1 + (k - r - 1) = k by omega]
            calc
              _ = (m ^ (r + 1) * m ^ (k - r - 1)) *
                  (y * rFibonacciPolynomial r x y (k - r)) := by ac_rfl
              _ = _ := by rw [hm]
  simpa only [hscale, Nat.add_sub_cancel] using
    sum_rFibonacciPolynomial hr (m * x) (m ^ (r + 1) * y) hP n

end MetaMathlibExt
