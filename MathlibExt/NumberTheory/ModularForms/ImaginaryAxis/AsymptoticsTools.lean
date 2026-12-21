/-
Copyright (c) 2025 Sphere Packing Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sphere Packing Lean contributors
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ModularForms/FG/AsymptoticsTools.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.ImaginaryAxis`; adapted the proofs to the current Mathlib API and replaced helpers
by Mathlib or ATLAS declarations; reduced the imports.
-/

module

public import MathlibExt.NumberTheory.ModularForms.SerreDerivative.AntiSerreDerPos

/-!
# Asymptotics tools on the imaginary axis

This file contains small analytic lemmas about functions on the upper half-plane along the
imaginary axis: the limit of `i t` as `t → ∞`, the derivative `D` of `z ↦ exp (c z)`, and the
preservation of real values on the imaginary axis by `D`.

## Main declarations
* `tendsto_ofComplex_I_mul_atTop_atImInfty`
* `mdifferentiable_cexp_mul`, `D_cexp_mul`
* `ResToImagAxis.Real.normalizedDerivOfComplex`
-/

open scoped Real Manifold Topology Derivative
open Filter Complex UpperHalfPlane
open MathlibExt.SerreDerivative

namespace MathlibExt.ImaginaryAxis

/-- As `t → ∞`, the point `i * t` tends to `atImInfty` in `ℍ`. -/
public lemma tendsto_ofComplex_I_mul_atTop_atImInfty :
    Tendsto (fun t : ℝ =>
      (UpperHalfPlane.ofComplex (Complex.I * t))) atTop UpperHalfPlane.atImInfty := by
  refine UpperHalfPlane.tendsto_comap_im_ofComplex.comp ?_
  refine tendsto_comap_iff.2 ?_
  have h : (Complex.im ∘ fun t : ℝ ↦ Complex.I * t) = id := by
    funext t
    simp
  rw [h]
  exact tendsto_id

/-- The map `z ↦ cexp (c * z)` is holomorphic on the upper half-plane. -/
public lemma mdifferentiable_cexp_mul (c : ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : UpperHalfPlane => cexp (c * (z : ℂ))) := fun z => by
  refine UpperHalfPlane.mdifferentiableAt_iff.2 ?_
  refine (differentiableAt_id.const_mul c).cexp.congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

/-- The operator `D` applied to `z ↦ cexp (c * z)` gives a scalar multiple of the same function. -/
public lemma D_cexp_mul (c : ℂ) (z : UpperHalfPlane) :
    D (fun w : UpperHalfPlane => cexp (c * (w : ℂ))) z =
      (c / (2 * π * Complex.I)) * cexp (c * (z : ℂ)) := by
  simp only [Derivative.normalizedDerivOfComplex]
  have h_agree :
      ((fun w : UpperHalfPlane => cexp (c * (w : ℂ))) ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds (z : ℂ)]
        fun w : ℂ => cexp (c * w) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hderiv :
      deriv (fun w : ℂ => cexp (c * w)) (z : ℂ) = c * cexp (c * (z : ℂ)) := by
    have hmul : HasDerivAt (fun w : ℂ => c * w) c (z : ℂ) := by
      simpa [mul_assoc] using (hasDerivAt_id (z : ℂ)).const_mul c
    exact ((Complex.hasDerivAt_exp (c * (z : ℂ))).scomp (z : ℂ) hmul).deriv
  simp [h_agree.deriv_eq, hderiv, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- If `F` is real-valued on the imaginary axis, then so is `D F`. -/
public lemma ResToImagAxis.Real.normalizedDerivOfComplex {F : UpperHalfPlane → ℂ}
    (hF : ResToImagAxis.Real F) (hFholo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) :
    ResToImagAxis.Real (D F) := by
  intro t ht
  have hderivC : HasDerivAt F.resToImagAxis (deriv F.resToImagAxis t) t :=
    (differentiableAt_resToImagAxis F hFholo t ht).hasDerivAt
  have h_im0 : (fun u : ℝ => (F.resToImagAxis u).im) =ᶠ[nhds t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds ht] with u hu
    tauto
  have hderiv_im :
      HasDerivAt (fun u : ℝ => (F.resToImagAxis u).im) (deriv F.resToImagAxis t).im t := by
    simpa using
      (hasDerivAt_const (x := t) (c := (Complex.imCLM : ℂ →L[ℝ] ℝ))).clm_apply hderivC
  have him_deriv : (deriv F.resToImagAxis t).im = 0 :=
    hderiv_im.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_im0)
  have hD : deriv F.resToImagAxis t = -2 * π * (D F).resToImagAxis t :=
    deriv_resToImagAxis_eq F hFholo ht
  simp_all

end MathlibExt.ImaginaryAxis
