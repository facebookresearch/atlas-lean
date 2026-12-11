/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Real Finset WithLp

/-- **Distance to the evaluation point attains the worst Lipschitz error of Gaussian smoothing.**
Let $Z$ be standard Gaussian in Euclidean $d$-space. For $h\ge0$, replacing $f(x)$ by
$E[f(x+hZ)]$ causes error at most $h E\|Z\|$ for every real 1-Lipschitz test. The test
$z\mapsto\|z-x\|$ attains the bound. The exact worst error is at most $h\sqrt d$,
including in dimension zero. No assertion about derivatives of the smoothed test is made.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.39 and Proposition 11.79, p. 380, which ask for a smooth
approximation of a multidimensional Lipschitz test with uniform error and derivative bounds. For
standard Gaussian convolution the optimal uniform error over the Lipschitz class and the stated
square-root dimension upper bound are proved here; the higher derivative estimates are not
claimed. -/
theorem lipschitz_gaussian_smoothing_error (d : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin d)) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let N := ∫ z, ‖z‖ ∂μ
    let err := fun f : EuclideanSpace ℝ (Fin d) → ℝ => |(∫ z, f (x+h • z) ∂μ)-f x|
    (∀ f, LipschitzWith 1 f → err f ≤ h*N) ∧ (∃ f,LipschitzWith 1 f ∧ err f=h*N) ∧
      N ≤ sqrt d := by
  intro μ N err
  have ni : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) μ :=
    (IsGaussian.integrable_id (μ := μ)).norm
  have scale (z : EuclideanSpace ℝ (Fin d)) : ‖h • z‖=h*‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
  constructor
  · intro f hf; have fc := hf.continuous
    have bound z : |f (x+h • z)-f x|≤h*‖z‖ := by
      simpa [Real.dist_eq,dist_eq_norm,scale] using hf.dist_le_mul (x+h • z) x
    have di : Integrable (fun z => f (x+h • z)-f x) μ :=
      (ni.const_mul h).mono' (by apply Continuous.aestronglyMeasurable; fun_prop)
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using bound z)
    have fi : Integrable (fun z => f (x+h • z)) μ := by
      have it := di.add (g := fun _ => f x) (integrable_const _)
      change Integrable (fun z => (f (x+h • z)-f x)+f x) μ at it
      simpa only [sub_add_cancel] using it
    have e : (∫ z, f (x+h • z)-f x ∂μ)=(∫ z, f (x+h • z) ∂μ)-f x := by
      rw [integral_sub fi (integrable_const _)]; simp
    change |(∫ z,f (x+h • z) ∂μ)-f x|≤_; rw [← e]
    apply (abs_integral_le_integral_abs ..).trans
    rw [show h*N=∫ z,h*‖z‖ ∂μ from (integral_const_mul ..).symm]
    exact integral_mono di.abs (ni.const_mul h) bound
  constructor
  · refine ⟨fun z => dist z x, LipschitzWith.dist_left x,?_⟩
    have pos : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
    simp [err,dist_eq_norm,scale,N,integral_const_mul,abs_of_nonneg hh,abs_of_nonneg pos]
  · have sq : (∫ z, ‖z‖^2 ∂μ) = d := by
      dsimp only [μ]; rw [← map_pi_eq_stdGaussian (ι := Fin d),
        integral_map (by fun_prop) (by fun_prop)]
      simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [integral_finsetSum]
      · have mom : (∫ z : ℝ,z^2 ∂gaussianReal 0 1)=1 := by
          have e := variance_eq_sub (μ := gaussianReal 0 1) IsGaussian.memLp_two_id
          simpa using e.symm
        have term (i : Fin d) :
            (∫ x : Fin d → ℝ, (x i)^2 ∂Measure.pi (fun _ => gaussianReal 0 1))=1 :=
          (integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (i := i)
            (f := fun x : ℝ => x^2) (by fun_prop)).trans mom
        simp only [term,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      · intro i _; exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1)
          (i := i) (f := fun y : ℝ => y^2)
          (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq
    have vn := variance_nonneg (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) μ
    have norm2 : MemLp (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) 2 μ :=
      (IsGaussian.memLp_two_id (μ := μ)).norm
    rw [variance_eq_sub norm2] at vn
    change 0 ≤ (∫ z, ‖z‖^2 ∂μ)-N^2 at vn; rw [sq] at vn
    exact le_sqrt_of_sq_le (by linarith)

end MathlibExt.Complexity
