/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Coordinate bounds for Gaussian Wald ellipsoids

A single marginal of a centered Gaussian can certify undercoverage of an ellipsoid,
without diagonalizing either covariance matrix. Probabilities below use an open cutoff.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped Matrix

namespace ProbabilityTheory.GaussianWald

/-- The quadratic Wald statistic is `zᵀ V⁻¹ z`, with the ordinary matrix inverse.
Inputs: `V` is a real square matrix indexed by a finite type and `z` is a real vector.
On singular matrices Lean's totalized inverse is zero.
Sources: Willis, *Confidence sets for phylogenetic trees*, arXiv:1607.08288v2, §4, (4). -/
noncomputable def statistic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ := z ⬝ᵥ V⁻¹ *ᵥ z

/-- The bivariate Wald statistic dominates the squared standardized second coordinate.
Hypothesis: the symmetric matrix with entries `a,b;b,d` has `d > 0`.
Hypothesis: its determinant `ad-b²` is positive.
Inputs: `z` is any real pair.
Sources: derived here by completing the square for the quadratic form in Willis,
arXiv:1607.08288v2, §4, (4). -/
theorem snd_sq_div_le {a b d : ℝ} (hd : 0 < d) (hdet : 0 < a * d - b ^ 2)
    (z : Fin 2 → ℝ) : z 1 ^ 2 / d ≤ statistic !![a, b; b, d] z := by
  have hne := hdet.ne'
  rw [statistic, Matrix.inv_def, Matrix.adjugate_fin_two_of, Matrix.det_fin_two_of,
    Ring.inverse_eq_inv]
  simp only [Fin.isValue, smul_of, smul_cons, smul_eq_mul, mul_neg, Matrix.smul_empty, cons_mulVec,
    cons_dotProduct, neg_mul, dotProduct_of_isEmpty, add_zero, empty_mulVec, dotProduct_cons,
    ge_iff_le]
  have hdet' : 0 < d * a - b ^ 2 := by simpa only [mul_comm d a] using hdet
  field_simp [hd, hdet, hdet', hne]
  change z 1 ^ 2 * (d * a - b ^ 2) ≤ d *
    (z 0 * (d * z 0 + -(b * z 1)) + z 1 * (-(z 0 * b) + a * z 1))
  nlinarith [sq_nonneg (d * z 0 - b * z 1)]

private theorem exp_neg_quadratic_bound (u : ℝ) (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos u)]
  have hpos : 0 ≤ 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have h := mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hu) hpos
  nlinarith [sq_nonneg (u ^ 2)]

/-- A polynomial upper bound for the probability of a centered standard normal interval.
Hypothesis: the half-width `r` is nonnegative.
The bound is `2(r − r³/6 + r⁵/40)/√(2π)`, obtained by integrating a quartic density bound.
Sources: derived here from the normal density, Abramowitz and Stegun (1964), §26.2.1. -/
theorem std_normal_interval_upper {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real (Ioo (-r) r) ≤
      2 * (r - r ^ 3 / 6 + r ^ 5 / 40) / √(2 * π) := by
  have hab : -r ≤ r := by linarith
  have hpdf : (gaussianReal 0 1).real (Ioo (-r) r) =
      (√(2 * π))⁻¹ * ∫ x in (-r)..r, exp (-x ^ 2 / 2) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ =>
        gaussianPDFReal_nonneg _ _ _), intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    simp [gaussianPDFReal]
  have hle : (∫ x in (-r)..r, exp (-x ^ 2 / 2)) ≤
      ∫ x in (-r)..r, (1 - x ^ 2 / 2 + x ^ 4 / 8) := by
    apply intervalIntegral.integral_mono_on hab <;>
      try exact Continuous.intervalIntegrable (by fun_prop) _ _
    intro x _
    convert exp_neg_quadratic_bound (x ^ 2 / 2) (by positivity) using 1 <;> ring_nf
  have hint : (∫ x in (-r)..r, (1 - x ^ 2 / 2 + x ^ 4 / 8)) =
      2 * (r - r ^ 3 / 6 + r ^ 5 / 40) := by
    let F : ℝ → ℝ := fun x => x - x ^ 3 / 6 + x ^ 5 / 40
    have hd (x : ℝ) : HasDerivAt F (1 - x ^ 2 / 2 + x ^ 4 / 8) x := by
      dsimp [F]
      convert (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add
        (((hasDerivAt_id x).pow 5).div_const 40)) using 1 <;>
        first | (funext y; rfl) | (norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [F]
    ring
  rw [hpdf, ← div_eq_inv_mul, ← hint]
  exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)

/-- A quadratic acceptance region is no more probable than an interval of a normal marginal.
Hypothesis: `Y` has the standard normal law under the probability measure `P`.
Hypothesis: `k` is positive and `k Y² ≤ Q` pointwise.
Hypothesis: the radius `r` is nonnegative and the cutoff `c` is at most `k r²`.
The bound does not require independence of `Y` and any other coordinate.
Sources: derived here by projecting the ellipsoid in Willis, arXiv:1607.08288v2, §4, (4). -/
theorem coverage_le_interval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Q : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P)
    {k r c : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hc : c ≤ k * r ^ 2)
    (hQ : ∀ ω, k * Y ω ^ 2 ≤ Q ω) :
    P.real {ω | Q ω < c} ≤ (gaussianReal 0 1).real (Ioo (-r) r) := by
  have hsub : {ω | Q ω < c} ⊆ Y ⁻¹' Ioo (-r) r := by
    intro ω hω
    have hsq : (Y ω) ^ 2 < r ^ 2 := (mul_lt_mul_iff_right₀ hk).1
      ((hQ ω).trans_lt ((show Q ω < c from hω).trans_le hc))
    exact abs_lt.mp (by simpa only [abs_of_nonneg hr] using sq_lt_sq.mp hsq)
  exact (measureReal_mono hsub).trans_eq (congrArg ENNReal.toReal
    (hY.measure_eq (p := fun y => y ∈ Ioo (-r) r) measurableSet_Ioo))

end ProbabilityTheory.GaussianWald
