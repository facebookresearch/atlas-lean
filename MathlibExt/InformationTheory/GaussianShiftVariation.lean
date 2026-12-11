/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.MeasurePinsker
public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.MeasureTheory.Measure.WithDensity

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Set
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.MeasurePinsker
open scoped NNReal ENNReal

/-- **Total variation of an equal-variance Gaussian shift is attained at the midpoint.**
For Gaussian laws with ordered real means $a\le b$ and common variance $v>0$, total variation
is the difference between their probabilities of the half-line ending at $(a+b)/2$. Its
value is $2\Phi((b-a)/(2\sqrt v))-1$, where $\Phi$ is the standard normal distribution
function. The formula includes coincident means.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.7, (7.40), p. 134, translated to arbitrary ordered means.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_shift_variation (a b : ℝ) (hab : a ≤ b) (v : ℝ≥0) (hv : 0 < v) :
    let m := (a+b)/2
    let P := gaussianReal a v
    let Q := gaussianReal b v
    totalVariationDist P Q = P.real (Iic m)-Q.real (Iic m) ∧
      totalVariationDist P Q = 2*cdf (gaussianReal 0 1) ((b-a)/(2*√(v:ℝ)))-1 := by
  intro m P Q
  have v0 : 0<(v:ℝ) := hv
  have comp (x : ℝ) (lo : x≤m) : gaussianPDFReal b v x ≤ gaussianPDFReal a v x := by
    simp only [gaussianPDFReal_def]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr; apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp only [m] at lo; nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a+b-2*x by linarith)]
  have rev (x : ℝ) (hi : m ≤ x) : gaussianPDFReal a v x ≤ gaussianPDFReal b v x := by
    simp only [gaussianPDFReal_def]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr; apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp only [m] at hi; nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 2*x-a-b by linarith)]
  have hahn : IsHahnDecomposition Q P (Iic m) := by
    constructor
    · exact measurableSet_Iic
    · dsimp only [P,Q]
      rw [gaussianReal_of_var_ne_zero _ hv.ne',gaussianReal_of_var_ne_zero _ hv.ne',
        restrict_withDensity measurableSet_Iic,restrict_withDensity measurableSet_Iic]
      exact withDensity_mono (ae_restrict_of_forall_mem measurableSet_Iic fun x hx =>
        ENNReal.ofReal_le_ofReal (comp x hx))
    · dsimp only [P,Q]
      rw [gaussianReal_of_var_ne_zero _ hv.ne',gaussianReal_of_var_ne_zero _ hv.ne',
        restrict_withDensity measurableSet_Iic.compl,restrict_withDensity measurableSet_Iic.compl]
      exact withDensity_mono (ae_restrict_of_forall_mem measurableSet_Iic.compl fun x hx =>
        ENNReal.ofReal_le_ofReal (rev x (le_of_not_ge hx)))
  have eq := totalVariationDist_eq_of_isHahnDecomposition hahn
  rw [totalVariationDist_comm (μ := Q) (ν := P)] at eq
  refine ⟨eq,?_⟩; rw [eq]; dsimp only [P,Q]
  rw [← cdf_eq_real,← cdf_eq_real,cdf_gaussianReal_eq_std _ _ hv.ne',
    cdf_gaussianReal_eq_std _ _ hv.ne']
  have ea : (m-a)/√(v:ℝ)=(b-a)/(2*√(v:ℝ)) := by dsimp [m]; ring
  have eb : (m-b)/√(v:ℝ)=-((b-a)/(2*√(v:ℝ))) := by dsimp [m]; ring
  rw [ea,eb,cdf_gaussianReal_neg]; ring

end InformationTheory
