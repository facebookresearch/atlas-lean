/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- **Gaussian importance weights have a sharp proposal-variance threshold.**
Use centered scalar Gaussian laws with target variance $s>0$ and proposal variance $t>0$.
For a proposal draw, the importance weight is the target density divided by the proposal
density. Its mean is one. Its second moment is finite exactly when $2t>s$, in which case
its variance equals $t/\sqrt{s(2t-s)}-1$. At the threshold the weight is not square integrable.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, Part III, Exercise III.28, p. 337, sets up
importance sampling with a target-to-proposal density ratio. The Gaussian second-moment
threshold, boundary divergence and finite variance formula are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof here
are this formalization’s own. -/
public theorem gaussian_weight_variance (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) :
    let Q := gaussianReal 0 t
    let w := fun x => gaussianPDFReal 0 s x / gaussianPDFReal 0 t x
    (∫ x, w x ∂Q) = 1 ∧ (Integrable (fun x => w x ^ 2) Q ↔ (s : ℝ) < 2 * t) ∧
      ((s : ℝ) < 2 * t → variance w Q = t / √((s : ℝ) * (2 * t - s)) - 1) := by
  intro Q w
  have s0 : 0 < (s:ℝ) := hs; have t0 : 0 < (t:ℝ) := ht
  have den x := gaussianPDFReal_pos 0 t x ht.ne'
  have mean : (∫ x, w x ∂Q)=1 := by
    rw [integral_gaussianReal_eq_integral_smul ht.ne']
    simp only [smul_eq_mul,w,mul_div_cancel₀ _ (den _).ne']
    exact integral_gaussianPDFReal_eq_one 0 hs.ne'
  let C := √(2*π*(t:ℝ))/(2*π*(s:ℝ))
  let b := (2*(t:ℝ)-s)/(2*(s:ℝ)*t)
  have cp : 0<C := by dsimp [C]; positivity
  have coeff : 0<b ↔ (s:ℝ)<2*t := by
    dsimp [b]; rw [div_pos_iff_of_pos_right (by positivity),sub_pos]
  have row x : gaussianPDFReal 0 t x*w x^2 = C*exp (-b*x^2) := by
    have e : gaussianPDFReal 0 t x*w x^2 = (gaussianPDFReal 0 s x)^2/gaussianPDFReal 0 t x := by
      dsimp [w]; field_simp [(den x).ne']
    rw [e]; simp only [gaussianPDFReal_def,sub_zero,mul_pow,inv_pow,← exp_nat_mul]
    rw [mul_div_mul_comm,← exp_sub]; dsimp only [C,b]; congr 1
    · rw [sq_sqrt (by positivity)]; simp only [div_inv_eq_mul]; ring
    · push_cast; field_simp; ring
  have iff : Integrable (fun x => w x^2) Q ↔ 0<b := by
    dsimp only [Q]
    rw [gaussianReal_of_var_ne_zero _ ht.ne',integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF,smul_eq_mul,row]
    rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr cp.ne'),
      integrable_exp_neg_mul_sq_iff]
  refine ⟨mean,iff.trans coeff,?_⟩; intro h
  have b0 := coeff.mpr h
  have e : (∫ x, w x^2 ∂Q)=C*√(π/b) := by
    rw [integral_gaussianReal_eq_integral_smul ht.ne']
    simp only [smul_eq_mul,row,integral_const_mul,integral_gaussian]
  have me : Measurable w := (measurable_gaussianPDFReal _ _).div (measurable_gaussianPDFReal _ _)
  have lp : MemLp w 2 Q := (memLp_two_iff_integrable_sq me.aestronglyMeasurable).mpr (iff.mpr b0)
  rw [variance_eq_sub lp,mean,one_pow]; simp only [Pi.pow_apply]; rw [e]; congr 1
  have h0 : 0 < (s:ℝ)*(2*t-s) := mul_pos s0 (sub_pos.mpr h)
  have sq : (C*√(π/b))^2=((t:ℝ)/√((s:ℝ)*(2*t-s)))^2 := by
    dsimp only [C]; rw [mul_pow,div_pow,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
      sq_sqrt h0.le]
    dsimp only [b]; field_simp
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp sq

end InformationTheory
