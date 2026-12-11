/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Real

/-- **Gaussian resampling takes a translated quadratic exponential to another Gaussian bump.**
For $u>0$, $|r|\le1$ and center $b$, put $D=1+2u(1-r^2)$. The noisy response at $x$ is
$\exp(-u(rx-b)^2/D)/\sqrt D$. For $r\ne0$ its unique maximum is at $b/r$, of height
$1/\sqrt D$. At $r=0$ the response is independent of $x$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 11.12, p. 330, expresses the Gaussian noise operator by
resampling. The pointwise transform, maximum and location of the maximizer for a translated real
quadratic exponential are proved here; the test is not a normalized density. -/
theorem gaussian_bump_noise_response (u b r : ℝ) (hu : 0 < u) (hr : |r| ≤ 1) :
    let s := sqrt (1-r^2)
    let D := 1+2*u*(1-r^2)
    let H := fun x : ℝ => ∫ z, exp (-u*(r*x+s*z-b)^2) ∂gaussianReal 0 1
    (∀ x,H x=exp (-u*(r*x-b)^2/D)/sqrt D) ∧
      (r≠0 → ∀ x,H x ≤ 1/sqrt D ∧ (H x=1/sqrt D ↔ x=b/r)) ∧
      (r=0 → ∀ x,H x=exp (-u*b^2/(1+2*u))/sqrt (1+2*u)) := by
  intro s D H
  have plus : 0 ≤ 1+|r| := by positivity
  have rad : 0 ≤ 1-r^2 := by nlinarith only [sq_abs r,mul_nonneg (sub_nonneg.mpr hr) plus]
  have ss : s^2=1-r^2 := sq_sqrt rad
  have dp : 0<D := by dsimp [D]; nlinarith only [mul_nonneg hu.le rad]
  let A := D/2
  have ap : 0<A := div_pos dp (by norm_num)
  have DD : D=1+2*u*s^2 := by rw [ss]
  have root : (sqrt (2*π))⁻¹ * sqrt (π/A) = 1/sqrt D := by
    rw [one_div,←div_eq_inv_mul,←sqrt_div (by positivity : 0 ≤ π/A),←sqrt_inv]
    congr 1; dsimp only [A]; field_simp
  have formula x : H x=exp (-u*(r*x-b)^2/D)/sqrt D := by
    let a := r*x-b; let v := u*a*s/A
    have identity z : -(z^2)/2-u*(r*x+s*z-b)^2= -u*a^2/D-A*(z+v)^2 := by
      dsimp only [A,v,a]; rw [DD]; field_simp; ring
    have eq z : gaussianPDFReal 0 1 z * exp (-u*(r*x+s*z-b)^2) =
        ((sqrt (2*π))⁻¹*exp (-u*a^2/D))*exp (-A*(z+v)^2) := by
      simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
      rw [mul_assoc,←exp_add,mul_assoc,←exp_add]
      congr 2; linarith only [identity z]
    dsimp only [H]; rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp only [smul_eq_mul]
    simp_rw [eq]
    rw [integral_const_mul,integral_add_right_eq_self (fun z : ℝ => exp (-A*z^2)),integral_gaussian]
    calc _ = exp (-u*a^2/D)*((sqrt (2*π))⁻¹ * sqrt (π/A)) := by ring
         _ = _ := by rw [root]; ring
  refine ⟨formula,?_,?_⟩
  · intro ne x; rw [formula]; have sp := sqrt_pos.mpr dp
    have en := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hu.le) (sq_nonneg (r*x-b))) dp.le
    refine ⟨div_le_div_of_nonneg_right (exp_le_one_iff.mpr en) sp.le,?_⟩
    rw [div_left_inj₀ sp.ne',exp_eq_one_iff,div_eq_zero_iff]
    simp [dp.ne',hu.ne',eq_div_iff ne,mul_comm,sub_eq_zero]
  · rintro rfl x; rw [formula]; simp [D]

end MathlibExt.Probability
