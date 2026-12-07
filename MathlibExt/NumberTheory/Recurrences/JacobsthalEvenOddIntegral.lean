/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.Recurrences.KJacobsthal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.JacobsthalOffsetIntegral

/-!
# Integral representations of even- and odd-indexed Jacobsthal numbers

For every natural number `n`, the Jacobsthal numbers at indices `2 * n` and `2 * n + 1`
have integral representations over `[-1, 1]`, with integer exponent `n - 1`.
The proof specializes `jacobsthal_mul_add_eq_integral` from
`MathlibExt.NumberTheory.Recurrences.JacobsthalOffsetIntegral` at step `2` and offsets `0` and `1`.

## References

* Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
  k-Jacobsthal–Lucas Numbers*, INTEGERS 25 (2025), Article A74, pp. 1–15, Corollaries 2 and 4
  and Remark 2. <https://math.colgate.edu/~integers/z74/z74.pdf>
* Ahmet İpek, *Integral representations of the Jacobsthal and Jacobsthal-Lucas numbers*,
  Asia Mathematika 8(2) (2024), pp. 1–15, Corollaries 3.2 and 3.3, Theorem 4.1 and Remark 4.1.
  <https://doi.org/10.5281/zenodo.13948710>
-/

namespace MetaMathlibExt

/-- **Integral formulas for even- and odd-indexed Jacobsthal numbers.** Let $J_n = U_n(1, -2)$ be
the Jacobsthal numbers ($J_0 = 0$, $J_1 = 1$, $J_{n+2} = J_{n+1} + 2J_n$). For every natural
number $n$, in $\mathbb{R}$,
$$
J_{2n} = \frac{n}{2^n} \int_{-1}^{1} (5 + 3x)^{n-1}\,dx \quad\text{and}\quad
J_{2n+1} = \frac{1}{2^{n+1}} \int_{-1}^{1} \bigl(n + 5 + 3(n+1)x\bigr)(5 + 3x)^{n-1}\,dx,
$$
where $(5 + 3x)^{n-1}$ is an integer power (for $n = 0$ it is $(5 + 3x)^{-1}$).

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Corollary 2 (`integers-2025-A74-cor-2`). -/
public theorem jacobsthal_even_odd_eq_integral (n : ℕ) :
    (lucasU (kJacobsthalParams 1) (2 * n) : ℝ) =
        n / 2 ^ n * ∫ x in (-1 : ℝ)..1, (5 + 3 * x) ^ ((n : ℤ) - 1) ∧
      (lucasU (kJacobsthalParams 1) (2 * n + 1) : ℝ) =
        1 / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
          (n + 5 + 3 * (n + 1) * x) * (5 + 3 * x) ^ ((n : ℤ) - 1) := by
  constructor
  · rw [← Nat.add_zero (2 * n), jacobsthal_mul_add_eq_integral 2 n 0]
    simp only [lucasU_kJacobsthalParams_two, lucasV_kJacobsthalParams_two]
    norm_num [lucasU, lucasV]
    rw [pow_succ, mul_inv_rev, div_eq_mul_inv]
    ring
  · rw [jacobsthal_mul_add_eq_integral 2 n 1]
    simp only [lucasU_kJacobsthalParams_two, lucasV_kJacobsthalParams_two]
    norm_num [lucasU, lucasV, kJacobsthalParams]

end MetaMathlibExt
