/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stewart's integral formula for the Fibonacci numbers

An affine change of variables turns the integral into an integral of a power,
with endpoints twice the golden conjugate and twice the golden ratio. Evaluating
that integral gives Binet's formula.
-/

namespace MetaMathlibExt

/-- **Stewart's integral formula for the Fibonacci numbers.** For every integer $n \ge 1$, the
$n$-th Fibonacci number $F_n$ (with $F_0 = 0$ and $F_1 = 1$) satisfies
$$F_n = \frac{n}{2^n} \int_{-1}^{1} \left(1 + y\sqrt{5}\right)^{n-1} dy.$$

At $n=1$ the exponent is zero, so the integrand is identically one and the formula gives $F_1=1$.

Original source: S. M. Stewart, *A simple integral representation of the Fibonacci numbers*,
Math. Gaz. 107 (2023), no. 568, 120–123. <https://doi.org/10.1017/mag.2023.15>

See also: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
no. 2, 100–111, Corollary 5.1, p. 110 (`fq-2024-florez11012023-cor-5.1`).
<https://www.fq.math.ca/Papers/62-2/florez11012023.pdf> -/
public theorem fib_eq_integral_one_add_mul_sqrt_five {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℝ) = n / 2 ^ n * ∫ y in (-1 : ℝ)..1, (1 + y * Real.sqrt 5) ^ (n - 1) := by
  have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hindex : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hindex
  have hlo : 1 + Real.sqrt 5 * (-1) = 2 * Real.goldenConj := by
    unfold Real.goldenConj
    ring
  have hhi : 1 + Real.sqrt 5 * 1 = 2 * Real.goldenRatio := by
    unfold Real.goldenRatio
    ring
  have hIntegral : (∫ y in (-1 : ℝ)..1, (1 + y * Real.sqrt 5) ^ (n - 1)) =
      (Real.sqrt 5)⁻¹ • ∫ x in 2 * Real.goldenConj..2 * Real.goldenRatio, x ^ (n - 1) := by
    simpa only [mul_comm _ (Real.sqrt 5), hlo, hhi] using
      (intervalIntegral.integral_comp_add_mul (a := -1) (b := 1)
        (fun x : ℝ => x ^ (n - 1)) hsqrt 1)
  rw [Real.coe_fib_eq, hIntegral, integral_pow, hindex, hcast, smul_eq_mul, mul_pow, mul_pow,
    ← mul_sub]
  field_simp [hn₀, hsqrt]

end MetaMathlibExt
