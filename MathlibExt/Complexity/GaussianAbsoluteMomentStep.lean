/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Real Set

/-- **Absolute Gaussian moments obey a two-step recurrence for all real orders above $-1$.**
For a centered Gaussian with variance $v>0$, its absolute moment of order $s>-1$ is
$\Gamma((s+1)/2)(2v)^{(s+1)/2}/\sqrt{2\pi v}$. Raising the order by two multiplies the
moment by $v(s+1)$. The formula includes negative orders strictly above the integrability
threshold.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard normal density. The
absolute-moment formula for real orders greater than minus one at arbitrary positive variance,
together with the two-order recurrence, is proved here using the gamma integral. -/
theorem gaussian_absolute_moment_step (v : NNReal) (hv : v ≠ 0) (s : ℝ) (hs : -1 < s) :
    let M := fun t : ℝ => ∫ x : ℝ, |x|^t ∂gaussianReal 0 v
    M s=Gamma ((s+1)/2)*(2*(v:ℝ))^((s+1)/2)/sqrt (2*π*v) ∧
      0<M s ∧ M (s+2)=v*(s+1)*M s := by
  intro M
  have vv : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have base : 0<2*(v:ℝ) := by positivity
  have eval t (ht : -1<t) : M t=Gamma ((t+1)/2)*(2*(v:ℝ))^((t+1)/2)/sqrt (2*π*v) := by
    let b := (2*(v:ℝ))⁻¹
    have bp : 0<b := inv_pos.mpr base
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) zero_lt_two ht bp
    have kernel x : gaussianPDFReal 0 v x*|x|^t =
        (sqrt (2*π*v))⁻¹*(|x|^t*exp (-b*|x|^(2:ℝ))) := by
      dsimp only [gaussianPDFReal_def,b]; rw [rpow_two,sq_abs,sub_zero]; ring_nf
    dsimp only [M]; rw [integral_gaussianReal_eq_integral_smul hv]; simp only [smul_eq_mul]
    simp_rw [kernel]
    rw [integral_const_mul,integral_comp_abs (f := fun x : ℝ => x^t*exp (-b*x^(2:ℝ))),h]
    dsimp only [b]; rw [inv_rpow base.le,←rpow_neg base.le]
    have eq : -(-(t+1)/2)=(t+1)/2 := by ring
    rw [eq]; ring
  have pos : 0 < (s+1)/2 := by linarith
  have nz := (Gamma_pos_of_pos pos)
  refine ⟨eval s hs,by rw [eval s hs]; positivity,?_⟩
  rw [eval (s+2) (by linarith),eval s hs,show (s+2+1)/2=(s+1)/2+1 by ring,
    Gamma_add_one pos.ne',rpow_add_one base.ne']
  ring

end MathlibExt.Probability
