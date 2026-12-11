/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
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

Hypotheses:
- The incoming variance satisfies `u ≠ 0`.
- The outgoing variance satisfies `v ≠ 0`.

Sources: Schlägel and Lewis, *Robustness of movement models*, Appendix B, equation (38)
(equal variances); the unequal-variance formula is derived here by completing the square.
https://doi.org/10.1007/s00285-016-1005-5. -/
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
  have hexp : -(x - z) ^ 2 / (2 * v) + -(z - y) ^ 2 / (2 * u) =
      -(x - y) ^ 2 / (2 * ((u : ℝ) + v)) +
        -(z - ((u : ℝ) * x + v * y) / (u + v)) ^ 2 / (2 * (u * v / (u + v))) := by
    field_simp
    ring
  simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.sqrt _ )⁻¹ (Real.exp _) (Real.sqrt _)⁻¹,
    ← mul_inv, ← mul_inv, hnorm, ← Real.exp_add, ← Real.exp_add, hexp]

/-- Integrating over an intermediate point gives the Gaussian transition of summed variance,
pointwise in both endpoints. The two variances `u` and `v` must be nonzero.

Hypotheses:
- The incoming variance satisfies `u ≠ 0`.
- The outgoing variance satisfies `v ≠ 0`.

Sources: Schlägel and Lewis, *Robustness of movement models*, Appendix A, equations (27)–(28).
https://doi.org/10.1007/s00285-016-1005-5. -/
theorem integral_gaussianPDFReal_transition {u v : ℝ≥0} (hu : u ≠ 0) (hv : v ≠ 0)
    (x y : ℝ) : ∫ z, gaussianPDFReal z v x * gaussianPDFReal y u z =
      gaussianPDFReal y (u + v) x := by
  simp_rw [gaussianPDFReal_bridge_product hu hv]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one, mul_one]
  exact div_ne_zero (mul_ne_zero hu hv) (ne_of_gt (add_pos (pos_iff_ne_zero.mpr hu)
    (pos_iff_ne_zero.mpr hv)))

private theorem linearization_error {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hd : Differentiable ℝ (deriv w)) {M : ℝ} (hM : ∀ t, |deriv (deriv w) t| ≤ M)
    (y x : ℝ) : |w x - (w y + deriv w y * (x - y))| ≤ M * (x - y) ^ 2 := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let r t := w t - (w y + deriv w y * (t - y))
  have dr t : HasDerivAt r (deriv w t - deriv w y) t := by
    simpa only [r, Pi.sub_def, Pi.add_def, id_eq, mul_one, zero_add, sub_zero] using
      ((hw t).hasDerivAt.sub ((hasDerivAt_const t (w y)).add
        (((hasDerivAt_id t).sub_const y).const_mul (deriv w y))))
  have hl t : |deriv w t - deriv w y| ≤ M * |t - y| :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hd s) (fun s _ => hM s) (Set.mem_univ y) (Set.mem_univ t)
  have ht (t : ℝ) (h : t ∈ Set.uIcc y x) : |t - y| ≤ |x - y| := by
    rcases le_total y x with hxy | hxy
    · rw [Set.uIcc_of_le hxy] at h
      rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith [h.2]
    · rw [Set.uIcc_of_ge hxy] at h
      rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [h.1]
  have h := (convex_uIcc (𝕜 := ℝ) y x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (dr t).hasDerivWithinAt) (fun t h => (hl t).trans (by
      exact mul_le_mul_of_nonneg_left (ht t h) hM₀)) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [r, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using h

/-- Gaussian averaging changes a twice differentiable real function by at most `M` times the
variance, uniformly in its center. Both `w` and its derivative are differentiable on the
whole line and the absolute second derivative is everywhere at most `M`. No bound on `w`
itself or on its first derivative is required. Integrability is part of the conclusion.

Hypotheses:
- The function `w : ℝ → ℝ` is differentiable everywhere.
- Its derivative is differentiable everywhere.
- There is a common bound `|w′′(t)| ≤ M` for every `t`.

Sources: Schlägel and Lewis, *Robustness of movement models*, Appendix B, equations (40)–(42);
the bound with the non-sharp constant `M` follows from two mean-value estimates.
https://doi.org/10.1007/s00285-016-1005-5. -/
theorem gaussianReal_integrable_mean_error {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hd : Differentiable ℝ (deriv w)) {M : ℝ} (hM : ∀ t, |deriv (deriv w) t| ≤ M)
    (y : ℝ) (v : ℝ≥0) : Integrable w (gaussianReal y v) ∧
      |(∫ z, w z ∂gaussianReal y v) - w y| ≤ M * v := by
  let μ := gaussianReal y v
  let l (z : ℝ) := w y + deriv w y * (z - y)
  have hi : Integrable (fun z : ℝ => z) μ := (memLp_id_gaussianReal 1).integrable (by norm_num)
  have hi' : Integrable (fun z : ℝ => z - y) μ := hi.sub (integrable_const y)
  have hl : Integrable l μ := (integrable_const (w y)).add (hi'.const_mul _)
  have hs : Integrable (fun z : ℝ => (z - y) ^ 2) μ :=
    ((memLp_id_gaussianReal 2).sub (memLp_const y)).integrable_sq
  have hval : ∫ z, (z - y) ^ 2 ∂μ = v := by
    have h := variance_fun_id_gaussianReal (μ := y) (v := v)
    rwa [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  have hm : ∫ z, l z ∂μ = w y := by
    simp only [l, integral_add (integrable_const _) (hi'.const_mul _), integral_const_mul,
      integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, μ,
      integral_id_gaussianReal, sub_self, mul_zero, add_zero]
  have hb : ∀ᵐ z ∂μ, ‖w z - l z‖ ≤ M * (z - y) ^ 2 :=
    .of_forall (linearization_error hw hd hM y)
  have hr := (hs.const_mul M).mono'
    ((hw.continuous.sub (by dsimp [l]; fun_prop)).aestronglyMeasurable) hb
  have hwI : Integrable w μ := by
    convert hr.add hl using 1
    ext z
    change w z = w z - l z + l z
    ring
  refine ⟨hwI, ?_⟩
  have h := norm_integral_le_of_norm_le (hs.const_mul M) hb
  simpa only [integral_sub hwI hl, hm, integral_const_mul, hval, Real.norm_eq_abs] using h

end ProbabilityTheory
