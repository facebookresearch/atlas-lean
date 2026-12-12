/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real MeasureTheory ProbabilityTheory Set

private lemma normal_third : (∫ z : ℝ, |z|^3 ∂gaussianReal 0 1)=2*sqrt (2/π) := by
  have half : (∫ x in Ioi (0:ℝ),x^3*exp (-(1/2:ℝ)*x^2))=2 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_nat_eq_factorial] at h; simpa using h
  have all : (∫ x : ℝ, |x|^3*exp (-(1/2:ℝ)*x^2))=4 := by
    have h := integral_comp_abs (f := fun t : ℝ => t^3*exp (-(1/2:ℝ)*t^2))
    simp only [sq_abs,half] at h; linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have kernel x : gaussianPDFReal 0 1 x • |x|^3=(sqrt (2*π))⁻¹*(|x|^3*exp (-(1/2:ℝ)*x^2)) := by
    simp [gaussianPDFReal_def]; ring_nf
  simp_rw [kernel]; rw [integral_const_mul,all,sqrt_div (by norm_num),sqrt_mul (by norm_num)]
  have root := sq_sqrt (show (0:ℝ)≤2 by norm_num)
  field_simp [sqrt_ne_zero'.mpr pi_pos,sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]; nlinarith

/-- **Absolute third-moment cost of a Gaussian replacement.**
Let $X$ be a real input with finite third moment on a probability space. Put
$\sigma=(\mathbb E X^2)^{1/2}$ and let $Z$ be standard Gaussian. The replacement
$\sigma Z$ has absolute third moment $2\sqrt{2/\pi}\,\sigma^3$, at most
$2\sqrt{2/\pi}\,\mathbb E|X|^3$. For a centered input this matches its variance,
including when that variance vanishes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, proof of the Variant Berry–Esseen Theorem, displayed Gaussian replacement
estimate, p. 356. The display computes the Gaussian third absolute moment for a centered
replacement with matched variance. The formulation with the raw second moment of a possibly
uncentered input is proved here. -/
theorem gaussian_replacement_third_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (mem : MemLp X 3 μ) :
    let σ := sqrt (∫ x, X x ^ 2 ∂μ)
    let G := ∫ z : ℝ, |σ*z|^3 ∂gaussianReal 0 1
    G = 2*sqrt (2/π)*σ^3 ∧ G ≤ 2*sqrt (2/π)*(∫ x, |X x|^3 ∂μ) := by
  intro σ G; have sn : 0≤σ := sqrt_nonneg _
  have exactG : G=2*sqrt (2/π)*σ^3 := by
    dsimp only [G]
    simp_rw [abs_mul,abs_of_nonneg sn,mul_pow]; rw [integral_const_mul,normal_third]; ring
  have mono : lpNorm X 2 μ ≤ lpNorm X 3 μ := ENNReal.toReal_mono mem.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have two : lpNorm X 2 μ=σ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
      mem.aestronglyMeasurable]
    norm_num [σ,sqrt_eq_rpow,Real.norm_eq_abs,sq_abs,one_div]
  have three : lpNorm X 3 μ^3=∫ x,|X x|^3 ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := 3) (by norm_num) (by norm_num)
      mem.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat,Real.rpow_natCast,Real.norm_eq_abs]
    rw [← rpow_mul_natCast (integral_nonneg fun x => by positivity)]; norm_num
  refine ⟨exactG,?_⟩; rw [exactG, ← three, ← two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg mono _) (by positivity)

end MathlibExt.Complexity
