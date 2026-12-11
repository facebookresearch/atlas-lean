/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Real

/-- **Gaussian noise transports exponential densities by scaling their parameter.**
Write $W_a(x)=\exp(ax-a^2/2)$ under the standard normal law. Resampling at correlation
$r\in[-1,1]$ sends $W_a$ pointwise to $W_{ra}$. Its Gaussian inner product with $W_b$
before resampling is $e^{ab}$. The squared distance is $e^{a^2}+e^{b^2}-2e^{ab}$, zero
exactly when $a=b$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 11.12, p. 330, and equations (11.7)–(11.8), p. 337, give
Gaussian resampling and the normalized-exponential generating identity for correlated Gaussians.
The exact density transport at signed correlation, mean-square separation formula and
injectivity of the parameter are proved here for real exponential densities. -/
theorem gaussian_exponential_density_transport (a b : ℝ) :
    let μ := gaussianReal 0 1
    let W := fun (s x : ℝ) => exp (s*x-s^2/2)
    (∀ r ∈ Set.Icc (-1:ℝ) 1, ∀ x : ℝ, (∫ z, W a (r*x+sqrt (1-r^2)*z) ∂μ)=W (r*a) x) ∧
      (∫ z, W a z * W b z ∂μ)=exp (a*b) ∧
      (∫ z,(W a z-W b z)^2 ∂μ)=exp (a^2)+exp (b^2)-2*exp (a*b) ∧
      ((∫ z,(W a z-W b z)^2 ∂μ)=0 ↔ a=b) := by
  intro μ W
  have mg (t : ℝ) : (∫ z, exp (t*z) ∂μ)=exp (t^2/2) := by
    simpa only [μ,mgf,id_eq,zero_mul,mul_zero,NNReal.coe_one,one_mul,zero_add] using
      congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  have pair (p q z : ℝ) : W p z*W q z=exp (-(p^2+q^2)/2)*exp ((p+q)*z) := by
    dsimp [W]; rw [←exp_add,←exp_add]; congr 1; ring
  have prodInt p q : Integrable (fun z => W p z*W q z) μ := by
    simp_rw [pair]; exact (integrable_exp_mul_gaussianReal _).const_mul _
  have inner p q : (∫ z,W p z*W q z ∂μ)=exp (p*q) := by
    simp_rw [pair]; rw [integral_const_mul,mg,←exp_add]; congr 1; ring
  have sep : (∫ z,(W a z-W b z)^2 ∂μ)=exp (a^2)+exp (b^2)-2*exp (a*b) := by
    have term z : (W a z-W b z)^2 = W a z*W a z+W b z*W b z-2*(W a z*W b z) := by ring
    have hs : Integrable (fun z => W a z*W a z+W b z*W b z) μ := (prodInt a a).add (prodInt b b)
    simp_rw [term]; rw [integral_sub hs ((prodInt a b).const_mul (2:ℝ)),
      integral_add (prodInt a a) (prodInt b b),integral_const_mul,inner,inner,inner,sq,sq]
  refine ⟨?_,inner a b,sep,?_⟩
  · intro r hr x
    have sqr := sq_sqrt (show 0 ≤ 1-r^2 by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.1)])
    have ex z : W a (r*x+sqrt (1-r^2)*z) = exp (a*r*x-a^2/2)*exp ((a*sqrt (1-r^2))*z) := by
      rw [←exp_add]; dsimp [W]; congr 1; ring
    simp_rw [ex]; rw [integral_const_mul,mg,←exp_add]; dsimp [W]; congr 1
    nlinarith only [congrArg (· * a^2) sqr]
  · rw [sep]; constructor
    · intro eq; by_contra ne
      have lt : a*b < (a^2+b^2)/2 := by nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      have h := exp_lt_exp.mpr lt
      have ar : 2*exp ((a^2+b^2)/2) ≤ exp (a^2)+exp (b^2) := by
        have e : exp ((a^2+b^2)/2) = exp (a^2/2)*exp (b^2/2) := by rw [←exp_add]; congr 1; ring
        have half (t : ℝ) : exp (t/2)^2=exp t := by rw [sq,←exp_add]; congr 1; ring
        rw [e]; nlinarith only [sq_nonneg (exp (a^2/2)-exp (b^2/2)),half (a^2),half (b^2)]
      linarith
    · rintro rfl; rw [←sq]; ring

end MathlibExt.Probability
