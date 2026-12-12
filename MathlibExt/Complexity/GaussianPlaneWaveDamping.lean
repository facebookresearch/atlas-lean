/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Complex

/-- **Gaussian noise scales a plane wave's frequency and damps its amplitude.**
For real $u,x$ and $-1\le r\le1$, resampling $x$ as $rx+\sqrt{1-r^2}Z$ for a standard
normal $Z$ transforms $e^{iux}$ into $e^{-u^2(1-r^2)/2+iurx}$. In time $t\ge0$, with
$r=e^{-t}$, the derivative of this response is the response times $-u^2r^2-iurx$. At the
initial time this is the right derivative; the displayed formula extends smoothly to all
real times without interpreting negative time as a resampling law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 11.12, p. 330, defines the Gaussian noise operator for real
functions, and Proposition 11.27, p. 335, gives its time evolution. The complex plane-wave
formula, including its phase, damping factor and time derivative at each real observation, is
proved here from the Gaussian characteristic function. -/
theorem gaussian_plane_wave_damping (u x : ℝ) :
    let U := fun r : ℝ => ∫ z : ℝ, cexp (Complex.I * u *
      ((r*x + Real.sqrt (1-r^2)*z : ℝ) : ℂ)) ∂gaussianReal 0 1
    let A := fun r : ℝ => cexp ((-(u^2)*(1-r^2)/2 : ℝ) + Complex.I * u * (r*x : ℝ))
    (∀ r ∈ Set.Icc (-1 : ℝ) 1, U r = A r) ∧
      ∀ t : ℝ, 0 ≤ t → let r := Real.exp (-t)
        HasDerivWithinAt (fun s => U (Real.exp (-s)))
          (((-(u^2)*r^2 : ℝ) - Complex.I*u*(r*x : ℝ)) * A r) (Set.Ici 0) t := by
  intro U A
  have form r (hr : r ∈ Set.Icc (-1:ℝ) 1) : U r = A r := by
    let v := u * Real.sqrt (1-r^2)
    have sr := Real.sq_sqrt (show 0 ≤ 1-r^2 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.1)])
    have sep (z : ℝ) : cexp (Complex.I*u*((r*x+Real.sqrt (1-r^2)*z : ℝ) : ℂ)) =
        cexp (Complex.I*u*(r*x : ℝ)) * cexp ((v:ℂ)*z*Complex.I) := by
      rw [← Complex.exp_add]; congr 1; dsimp [v]; push_cast; ring
    have cs : ((Real.sqrt (1-r^2) : ℝ) : ℂ)^2 = 1-(r:ℂ)^2 := by exact_mod_cast sr
    dsimp only [U,A]; simp_rw [sep]
    rw [integral_const_mul,← charFun_apply_real,charFun_gaussianReal,
      ← Complex.exp_add]; congr 1; dsimp [v]; push_cast; norm_num
    linear_combination -(u:ℂ)^2/2 * cs
  refine ⟨form, ?_⟩; intro t ht r
  let v := fun s : ℝ => Real.exp (-s)
  have dv : HasDerivAt v (-r) t := by simpa [v,r] using ((hasDerivAt_id t).neg.exp)
  have re : HasDerivAt (fun s => -u^2*(1-v s^2)/2) (-u^2*r^2) t := by
    convert (((dv.pow 2).const_sub 1).const_mul (-(u^2))).div_const 2 using 1
    dsimp [v,r]; ring
  have im : HasDerivAt (fun s => v s*x) (-(r*x)) t := by simpa using dv.mul_const x
  have de := (re.ofReal_comp.add (im.ofReal_comp.const_mul (Complex.I*(u:ℂ)))).cexp
  have smooth : HasDerivAt (fun s => A (v s))
      (((-(u^2)*r^2 : ℝ) - Complex.I*u*(r*x : ℝ))*A r) t := by
    simpa only [A,Pi.add_def,Pi.smul_apply,ofReal_neg,neg_mul,mul_neg,sub_eq_add_neg,
      Complex.exp_eq_exp_ℂ,mul_comm] using de
  apply smooth.hasDerivWithinAt.congr_of_mem _ ht
  intro s hs; apply form
  exact ⟨by linarith [Real.exp_pos (-s)],Real.exp_le_one_iff.mpr (by linarith [show 0≤s from hs])⟩

end MathlibExt.Probability
