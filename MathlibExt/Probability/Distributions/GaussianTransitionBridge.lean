/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Composition of Gaussian transition densities

All variances below are variances, not standard deviations. The pointwise identities are
for Lebesgue densities, rather than equality of measures up to a null set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The product of two successive Gaussian densities factors into the density of the endpoint
and the density of the intermediate position conditional on the endpoints.
The variances `u` and `v` are both nonzero. The intermediate mean is `(u*x + v*y)/(u+v)`
and its variance is `u*v/(u+v)` for starting point `y` and endpoint `x`.

Sources: Schlägel and Lewis, *Robustness of movement models*, Appendix B, equation (38)
(equal variances); the unequal-variance formula is derived here by completing the square. -/
theorem gaussianPDFReal_bridge_product {u v : ℝ≥0} (hu : u ≠ 0) (hv : v ≠ 0) (x y z : ℝ) :
    gaussianPDFReal z v x * gaussianPDFReal y u z =
      gaussianPDFReal y (u + v) x *
        gaussianPDFReal (((u : ℝ) * x + v * y) / (u + v)) (u * v / (u + v)) z := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast (pos_iff_ne_zero.mpr hu)
  have hv' : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hs : (0 : ℝ) < u + v := add_pos hu' hv'
  have hnorm : Real.sqrt (2 * Real.pi * v) * Real.sqrt (2 * Real.pi * u) =
      Real.sqrt (2 * Real.pi * (u + v : ℝ)) *
        Real.sqrt (2 * Real.pi * ((u : ℝ) * v / (u + v))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    <;> ring
  have hexp : -(x - z) ^ 2 / (2 * v) + -(z - y) ^ 2 / (2 * u) =
      -(x - y) ^ 2 / (2 * ((u : ℝ) + v)) +
        -(z - ((u : ℝ) * x + v * y) / (u + v)) ^ 2 / (2 * (u * v / (u + v))) := by
    field_simp
    <;> ring
  simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.sqrt _ )⁻¹ (Real.exp _) (Real.sqrt _)⁻¹,
    ← mul_inv, ← mul_inv, hnorm, ← Real.exp_add, ← Real.exp_add, hexp]

/-- Integrating over an intermediate point gives the Gaussian transition of summed variance,
pointwise in both endpoints. The two variances `u` and `v` must be nonzero.

Sources: Schlägel and Lewis, *Robustness of movement models*, Appendix A, equations (27)–(28). -/
theorem integral_gaussianPDFReal_transition {u v : ℝ≥0} (hu : u ≠ 0) (hv : v ≠ 0)
    (x y : ℝ) : ∫ z, gaussianPDFReal z v x * gaussianPDFReal y u z =
      gaussianPDFReal y (u + v) x := by
  simp_rw [gaussianPDFReal_bridge_product hu hv]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one, mul_one]
  exact div_ne_zero (mul_ne_zero hu hv) (ne_of_gt (add_pos (pos_iff_ne_zero.mpr hu)
    (pos_iff_ne_zero.mpr hv)))

end ProbabilityTheory
