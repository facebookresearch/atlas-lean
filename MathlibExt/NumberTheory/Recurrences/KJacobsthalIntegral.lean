/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.KJacobsthal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral
import Mathlib.Tactic.Ring

/-!
# Integral representation of k-Jacobsthal numbers at multiples

For natural numbers $k$, $\ell$ and $n$, the integral formula for $J_{k,\ell n}$ follows from the
companion integral formula with initial values $(0,1)$. This specialization also covers $k = 0$,
which the source excludes. The exponent is an integer, and the prefactor vanishes at $n = 0$.

## References

* Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
  k-Jacobsthal–Lucas Numbers*, INTEGERS 25 (2025), Article A74, pp. 1–15, Theorem 1, p. 3;
  the companion sequence specialization is in Section 4, p. 9, and the companion integral
  is Theorem 12, p. 12. https://math.colgate.edu/~integers/z74/z74.pdf
-/

namespace MetaMathlibExt

local notation "J[" k ", " n "]" => (lucasU (kJacobsthalParams k) n : ℝ)
local notation "jL[" k ", " n "]" => (lucasV (kJacobsthalParams k) n : ℝ)
local notation "Δ[" k "]" => Real.sqrt ((k : ℝ) ^ 2 + 8)

/-- **Integral representation of k-Jacobsthal numbers at multiples.** Let $k$, $\ell$ and $n$ be
natural numbers, let $J_{k,n} = U_n(k, -2)$ and $j_{k,n} = V_n(k, -2)$ be the $k$-Jacobsthal and
$k$-Jacobsthal–Lucas numbers, and let $\Delta_k = \sqrt{k^2 + 8}$. Then
$$J_{k,\ell n} = \frac{n J_{k,\ell}}{2^n} \int_{-1}^{1}
(j_{k,\ell} + \Delta_k J_{k,\ell} x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 1 (`integers-2025-A74-thm-1`). -/
public theorem lucasU_kJacobsthal_mul_eq_integral (k ℓ n : ℕ) :
    (lucasU (kJacobsthalParams k) (ℓ * n) : ℝ) =
      n * J[k, ℓ] / 2 ^ n *
        ∫ x in (-1 : ℝ)..1, (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1) := by
  have h := companionKJacobsthal_mul_eq_integral k ℓ n 0 1
  rw [companionKJacobsthal_zero_one] at h
  simp only [Int.cast_zero, Int.cast_one, zero_mul, zero_add, sub_zero, mul_one, add_zero] at h
  rw [h, intervalIntegral.integral_const_mul, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end MetaMathlibExt
