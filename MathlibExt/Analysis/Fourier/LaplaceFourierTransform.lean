/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fourier transforms of `e^{-|x|}` and of the Poisson kernel on the line

With the convention $\hat f(u)=\int e^{iux}f(x)\,dx$:

* $e^{-|x|}$ has transform $2/(1+u^2)$: split the line at $0$ and integrate the exponentials
  $e^{(iu\mp1)x}$;
* for $y>0$ the Poisson kernel $P(x,y)=\frac1\pi\frac{y}{x^2+y^2}$ has transform $e^{-|u|y}$. The
  transform of $e^{-|x|}$ is integrable, so Fourier inversion recovers $e^{-|x|}$ from
  $2/(1+u^2)$; rescaling the variable gives the transform of $P(\cdot,y)$.
-/

public section

open Complex MeasureTheory Set Real
open scoped FourierTransform

namespace LaplaceFourierTransform

private theorem integrableOn_Ioi (u : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (u * x * I) * Real.exp (-|x|)) (Ioi 0) := by
  refine (integrableOn_exp_mul_complex_Ioi (a := u * I - 1) (by simp) 0).congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  simp only [abs_of_pos (show (0 : ℝ) < x from hx), ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem integrableOn_Iic (u : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (u * x * I) * Real.exp (-|x|)) (Iic 0) := by
  refine (integrableOn_exp_mul_complex_Iic (a := u * I + 1) (by simp) 0).congr_fun
    (fun x hx ↦ ?_) measurableSet_Iic
  simp only [abs_of_nonpos (show x ≤ 0 from hx), ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem integrable (u : ℝ) :
    Integrable fun x : ℝ ↦ Complex.exp (u * x * I) * Real.exp (-|x|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (integrableOn_Iic u).union (integrableOn_Ioi u)

/-- **The Fourier transform of $e^{-|x|}$.** For every real $u$,
$\int_{\mathbb R}e^{iux}e^{-|x|}\,dx=\dfrac{2}{1+u^2}$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 24.4(1), p. 366, with the convention (16.1), p. 161,
https://bass.math.uconn.edu/; the exercise asks for a constant times $1/(1+u^2)$. The value $2$ of
the constant and the proof are derived here. -/
theorem integral_exp_mul_exp_neg_abs (u : ℝ) :
    ∫ x : ℝ, Complex.exp (u * x * I) * Real.exp (-|x|) = 2 / (1 + u ^ 2) := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (integrableOn_Iic u) (integrableOn_Ioi u)]
  have h1 : ∫ x in Iic (0 : ℝ), Complex.exp (u * x * I) * Real.exp (-|x|) =
      ∫ x in Iic (0 : ℝ), Complex.exp ((u * I + 1) * x) := by
    refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    rw [abs_of_nonpos hx, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : ∫ x in Ioi (0 : ℝ), Complex.exp (u * x * I) * Real.exp (-|x|) =
      ∫ x in Ioi (0 : ℝ), Complex.exp ((u * I - 1) * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_of_pos hx, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, h2, integral_exp_mul_complex_Iic (by simp), integral_exp_mul_complex_Ioi (by simp)]
  have hp : (u : ℂ) * I + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hm : (u : ℂ) * I - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hs : (1 : ℂ) + u ^ 2 ≠ 0 := by
    norm_cast; positivity
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **The Fourier transform of the Poisson kernel on the line.** For $y>0$ let
$P(x,y)=\dfrac1\pi\dfrac{y}{x^2+y^2}$. Then $\int_{\mathbb R}e^{iux}P(x,y)\,dx=e^{-|u|y}$ for every
real $u$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 24.4(2), p. 366, with the Poisson kernel (24.4), p. 354, in dimension one and the
convention (16.1), p. 161, https://bass.math.uconn.edu/. The proof is derived here. -/
theorem integral_exp_mul_poissonKernel {y : ℝ} (hy : 0 < y) (u : ℝ) :
    ∫ x : ℝ, Complex.exp (u * x * I) * ((y / (π * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) =
      Real.exp (-|u| * y) := by
  have hπ := Real.pi_pos
  set f : ℝ → ℂ := fun x ↦ ((Real.exp (-|x|) : ℝ) : ℂ) with hfdef
  have hfint : Integrable f := by simpa [f] using integrable 0
  have hFf : ∀ w, 𝓕 f w = 2 / (1 + ((2 * π * w : ℝ) : ℂ) ^ 2) := by
    intro w
    rw [fourier_real_eq_integral_exp_smul]
    have := integral_exp_mul_exp_neg_abs (-2 * π * w)
    rw [show ((-2 * π * w : ℝ) : ℂ) ^ 2 = ((2 * π * w : ℝ) : ℂ) ^ 2 by push_cast; ring] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [f, smul_eq_mul]
    congr 2
    push_cast; ring
  have hFint : Integrable (𝓕 f) := by
    have h1 : Integrable fun w : ℝ ↦ (1 + (2 * π * w) ^ 2)⁻¹ :=
      integrable_inv_one_add_sq.comp_mul_left' (by positivity)
    refine ((h1.const_mul 2).ofReal).congr (ae_of_all _ fun w ↦ ?_)
    rw [hFf]
    simp only [Complex.coe_algebraMap]
    push_cast
    ring
  have hcont : ContinuousAt f (u * y) := by fun_prop
  have hinv := hfint.fourierInv_fourier_eq hFint hcont
  rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul] at hinv
  -- the inversion formula, written with `e^{2πi(uy)w}`
  have hstar : ∫ w : ℝ, Complex.exp (((2 * π * (u * y) * w : ℝ) : ℂ) * I) *
      (2 / (1 + ((2 * π * w : ℝ) : ℂ) ^ 2)) = (Real.exp (-|u| * y) : ℂ) := by
    rw [show -|u| * y = -|u * y| by rw [abs_mul, abs_of_pos hy]; ring]
    rw [show ((Real.exp (-|u * y|) : ℝ) : ℂ) = f (u * y) from rfl, ← hinv]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [hFf, smul_eq_mul]
    congr 2
    push_cast; ring
  -- rescale `x = 2π y w`
  set g : ℝ → ℂ := fun x ↦ Complex.exp (u * x * I) * ((y / (π * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)
  have hscale := Measure.integral_comp_mul_left g (2 * π * y)
  have hg : ∀ w, g (2 * π * y * w) = ((1 / (2 * π * y) : ℝ) : ℂ) *
      (Complex.exp (((2 * π * (u * y) * w : ℝ) : ℂ) * I) *
        (2 / (1 + ((2 * π * w : ℝ) : ℂ) ^ 2))) := by
    intro w
    simp only [g]
    have he : (u : ℂ) * ((2 * π * y * w : ℝ) : ℂ) * I = ((2 * π * (u * y) * w : ℝ) : ℂ) * I := by
      push_cast; ring
    have hA : ((y / (π * ((2 * π * y * w) ^ 2 + y ^ 2)) : ℝ) : ℂ) =
        ((1 / (2 * π * y) : ℝ) : ℂ) * (2 / (1 + ((2 * π * w : ℝ) : ℂ) ^ 2)) := by
      rw [show (2 : ℂ) / (1 + ((2 * π * w : ℝ) : ℂ) ^ 2) = ((2 / (1 + (2 * π * w) ^ 2) : ℝ) : ℂ) by
        push_cast; ring, ← ofReal_mul]
      congr 1
      field_simp
      ring
    rw [he, hA]
    ring
  simp_rw [hg] at hscale
  rw [integral_const_mul, hstar] at hscale
  change ∫ x, g x = _
  have h2 : |(2 * π * y)⁻¹| = (2 * π * y)⁻¹ := abs_of_pos (by positivity)
  rw [h2] at hscale
  have hne : (2 * π * y) ≠ 0 := by positivity
  have hne' : ((2 * π * y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  rw [Complex.real_smul, ofReal_inv] at hscale
  have := congrArg (fun z : ℂ ↦ ((2 * π * y : ℝ) : ℂ) * z) hscale
  rw [← mul_assoc (((2 * π * y : ℝ) : ℂ)) (((2 * π * y : ℝ) : ℂ))⁻¹, mul_inv_cancel₀ hne',
    one_mul] at this
  rw [← this, ← mul_assoc, ← ofReal_mul, mul_one_div_cancel hne, ofReal_one, one_mul]

end LaplaceFourierTransform
