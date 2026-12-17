/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.Recurrences.KJacobsthal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-!
# An integral representation of Jacobsthal numbers with an offset

For natural numbers `ℓ`, `n` and `r`, we express the Jacobsthal numbers at indices `ℓ * n`
and `ℓ * n + r` as interval integrals on `[-1, 1]` with integer exponent `n - 1`.
At `n = 0`, the multiples formula has a vanishing prefactor.

## References

* Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
  k-Jacobsthal–Lucas Numbers*, INTEGERS 25 (2025), Article A74, pp. 1–15, Corollary 1 (p. 5)
  and Corollary 4 (p. 7). <https://math.colgate.edu/~integers/z74/z74.pdf>
* Ahmet İpek, *Integral representations of the Jacobsthal and Jacobsthal-Lucas numbers*,
  Asia Mathematika 8(2) (2024), pp. 1–15, Theorems 3.1 and 4.1 (positive step).
  <https://doi.org/10.5281/zenodo.13948710>
* The multiples formula specializes `lucasU_kJacobsthal_mul_eq_integral` from
  `MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralCompanionKJacobsthalMulEqIntegral`.
-/

namespace MetaMathlibExt

open MeasureTheory

local notation "J[" k ", " n "]" => (lucasU (kJacobsthalParams k) n : ℝ)
local notation "jL[" k ", " n "]" => (lucasV (kJacobsthalParams k) n : ℝ)

/-- **Integral representation of Jacobsthal numbers with an offset.** Let $\ell$, $n$ and $r$ be
natural numbers and let $J_n = U_n(1, -2)$ and $j_n = V_n(1, -2)$ be the Jacobsthal and
Jacobsthal–Lucas numbers (the case $k = 1$). Then
$$J_{\ell n + r} = \frac{1}{2^{n+1}} \int_{-1}^{1}
(n J_\ell j_r + J_r j_\ell + 3(n+1) J_\ell J_r x) (j_\ell + 3 J_\ell x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Corollary 4 (`integers-2025-A74-cor-4`). -/
public theorem jacobsthal_mul_add_eq_integral (ℓ n r : ℕ) :
    (lucasU (kJacobsthalParams 1) (ℓ * n + r) : ℝ) =
      1 / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
        (n * J[1, ℓ] * jL[1, r] + J[1, r] * jL[1, ℓ] +
            3 * (n + 1) * J[1, ℓ] * J[1, r] * x) *
          (jL[1, ℓ] + 3 * J[1, ℓ] * x) ^ ((n : ℤ) - 1) := by
  have hbinet := (lucas_binet_formulas_of_field (kJacobsthalParams 1) (2 : ℝ) (-1)
    (by norm_num [kJacobsthalParams]) (by norm_num [kJacobsthalParams])).1 (by norm_num)
  have hplus (m : ℕ) : jL[1, m] + 3 * J[1, m] = 2 * 2 ^ m := by
    rw [(hbinet m).1, (hbinet m).2]
    ring
  have hminus (m : ℕ) : jL[1, m] - 3 * J[1, m] = 2 * (-1) ^ m := by
    rw [(hbinet m).1, (hbinet m).2]
    ring
  rw [integral_affine_mul_affine_zpow_sub_one _ _ _ _ 3 (by norm_num) (by rw [hplus]; positivity),
    hplus ℓ, hminus ℓ, (hbinet (ℓ * n + r)).1]
  have hr₁ := hplus r
  have hr₂ := hminus r
  rw [show jL[1, r] / 3 + J[1, r] = 2 * 2 ^ r / 3 by linarith,
    show jL[1, r] / 3 - J[1, r] = 2 * (-1) ^ r / 3 by linarith]
  simp only [pow_add, pow_mul, mul_pow, pow_one]
  field_simp
  ring

/-- **Integral representation of Jacobsthal numbers at multiples.** Let $\ell$ and $n$ be natural
numbers and let $J_n = U_n(1, -2)$ and $j_n = V_n(1, -2)$ be the Jacobsthal and
Jacobsthal–Lucas numbers (the case $k = 1$). Then
$$J_{\ell n} = \frac{n J_\ell}{2^n} \int_{-1}^{1} (j_\ell + 3 J_\ell x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Corollary 1 (`integers-2025-A74-cor-1`). -/
public theorem jacobsthal_mul_eq_integral (ℓ n : ℕ) :
    (lucasU (kJacobsthalParams 1) (ℓ * n) : ℝ) =
      n * J[1, ℓ] / 2 ^ n * ∫ x in (-1 : ℝ)..1, (jL[1, ℓ] + 3 * J[1, ℓ] * x) ^ ((n : ℤ) - 1) := by
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 + 8) = 3 := by norm_num
  simpa only [Nat.cast_one, hsqrt] using lucasU_kJacobsthal_mul_eq_integral 1 ℓ n

end MetaMathlibExt
