/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fresnel diffraction by a planar screen

A Gaussian aperture integral defines the diffracted field and its plane-wave limit.

## i. Overview

In the scalar paraxial model, the screen at `z = 0` transmits the incident Gaussian on a
measurable aperture and blocks its complement. The time convention is `exp(-iωt)`; the
outgoing wave therefore has positive longitudinal and transverse phase. These definitions
implement the Fresnel approximation, not an error estimate for the electromagnetic field.

## ii. Key results

`gaussianField` integrates the damped quadratic phase on the aperture. `planeWaveField` takes
its limit from positive damping and returns no value when that limit does not exist.
`planeWaveField_of_measure_lt_top` identifies the limit for every aperture of finite area.

## iii. Table of contents

- A. The regularized aperture integral
- B. The plane-wave limit

## iv. References

M. Born and E. Wolf, *Principles of Optics*, seventh expanded edition (1999), §§8.3.2–8.3.3.
For the integral with an arbitrary aperture-plane amplitude, see Karlsruhe Institute of
Technology, *Fourier Optics*, §3.7.1, Eq. (3.68):
https://www.tfp.kit.edu/downloads/lehre_2012_ss/script_part5.pdf.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace PhyslibExt.Optics.Fresnel

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Positive" => Set.Ioi (0 : ℝ)
local notation "Aperture" => {s : Set Plane // MeasurableSet s}

/-! ## A. The regularized aperture integral -/

/-- For positive wavenumber `k` and distance `z`, the integrand at screen point `ξ` for
observation point `x` in the Euclidean plane is `exp(-ε‖ξ‖²) exp(i k‖x-ξ‖²/(2z))`.
The formula accepts real `ε`; `ε > 0` describes Gaussian illumination and `ε = 0` gives
the undamped phase.

Sources: Born and Wolf, *Principles of Optics*, 7th ed., §8.3.3 (Fresnel approximation);
KIT, *Fourier Optics*, Eq. (3.68), specialized here to a Gaussian amplitude. -/
def integrand (k z : Positive) (x : Plane) (ε : ℝ) (ξ : Plane) : ℂ :=
  (Real.exp (-ε * ‖ξ‖ ^ 2) : ℂ) *
    Complex.exp (((k : ℝ) * ‖x - ξ‖ ^ 2 / (2 * (z : ℝ)) : ℝ) * Complex.I)

/-- For positive `k, z`, planar `x, ξ`, and any real damping parameter `ε`, the norm of
the Fresnel integrand equals `exp(-ε‖ξ‖²)`.

Sources: Derived here from the unit modulus of the Fresnel phase in KIT, *Fourier Optics*,
Eq. (3.68). -/
lemma norm_integrand (k z : Positive) (x : Plane) (ε : ℝ) (ξ : Plane) :
    ‖integrand k z x ε ξ‖ = Real.exp (-ε * ‖ξ‖ ^ 2) := by
  rw [integrand, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For positive `k, z, ε`, any planar observation point `x` and every measurable aperture `A`,
the Gaussian-damped Fresnel integrand is absolutely integrable on `A` for planar area measure.

Sources: Derived here from the Gaussian bound for the Fresnel integral (KIT, *Fourier Optics*,
Eq. (3.68)) and Gaussian integrability. -/
lemma integrableOn_integrand (A : Aperture) (k z : Positive) (x : Plane) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (integrand k z x ε) A.val := by
  have hc : Continuous (integrand k z x ε) := by unfold integrand; fun_prop
  apply Integrable.integrableOn
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  simp only [norm_integrand]
  have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (ε : ℂ)) (show 0 < (ε : ℂ).re from hε) 0 (0 : Plane)).norm
  simpa [Complex.norm_exp, ← Complex.ofReal_pow, Complex.mul_re] using hg

/-- With time dependence `exp(-iωt)`, positive wavenumber `k` (wavelength `2π/k`) and `z > 0`,
the scalar field behind a measurable transmitting aperture `A` at planar position `x` is
`k exp(ikz)/(2π i z)` times the area integral of `exp(-ε‖ξ‖²) exp(i k‖x-ξ‖²/(2z))` over `A`.
Positive `ε` is the Gaussian beam model; the formula is extended to real `ε` to take its
right-hand limit. At `ε = 0` its integral has physical meaning as an ordinary integral only
when integrable; Lean's Bochner integral is zero for a nonintegrable function.

Sources: Born and Wolf, *Principles of Optics*, 7th ed., §§8.3.2–8.3.3; KIT, *Fourier Optics*,
Eq. (3.68), with Gaussian illumination on the aperture and zero transmission elsewhere. -/
def gaussianField (A : Aperture) (k z : Positive) (x : Plane) (ε : ℝ) : ℂ :=
  (k.val : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * z.val) *
    Complex.exp (((k : ℝ) * (z : ℝ) : ℝ) * Complex.I) * ∫ ξ in A.val, integrand k z x ε ξ

/-! ## B. The plane-wave limit -/

/-- For a measurable planar aperture `A`, positive wavenumber `k` and distance `z` and planar
point `x`, the plane-wave field is `some u` if the Gaussian-illuminated fields converge to `u`
as `ε → 0` from above, and `none` if they do not converge. No finite-area assumption is made.

Sources: Gaussian regularization of the scalar Fresnel integral in Born and Wolf,
*Principles of Optics*, 7th ed., §8.3.3; the one-sided limit is the convention used here. -/
def planeWaveField (A : Aperture) (k z : Positive) (x : Plane) : Option ℂ := by
  classical
  exact if h : ∃ u : ℂ, Tendsto (gaussianField A k z x) (𝓝[>] 0) (𝓝 u) then
    some h.choose else none

/-- For measurable `A`, positive `k, z`, planar `x` and complex `u`, the plane-wave field
has value `u` exactly when the regularized field tends to `u` as `ε → 0⁺`.

Sources: Derived here by uniqueness of the Gaussian regularization limit of the Fresnel integral. -/
lemma planeWaveField_eq_some_iff (A : Aperture) (k z : Positive) (x : Plane) (u : ℂ) :
    planeWaveField A k z x = some u ↔ Tendsto (gaussianField A k z x) (𝓝[>] 0) (𝓝 u) := by
  classical
  unfold planeWaveField
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hu => tendsto_nhds_unique h.choose_spec hu⟩
  · exact ⟨by simp, fun hu => (h ⟨u, hu⟩).elim⟩

/-- For a measurable aperture `A`, positive `k, z` and planar `x`, the undamped Fresnel
integrand is absolutely integrable over `A` if and only if `A` has finite area.

Sources: Derived here from the unit modulus of the quadratic phase in KIT, *Fourier Optics*,
Eq. (3.68). -/
lemma integrableOn_undamped_iff (A : Aperture) (k z : Positive) (x : Plane) :
    IntegrableOn (integrand k z x 0) A.val ↔ volume A.val < ⊤ := by
  have hc : Continuous (integrand k z x 0) := by unfold integrand; fun_prop
  rw [IntegrableOn, ← integrable_norm_iff hc.aestronglyMeasurable]
  simp only [norm_integrand, neg_zero, zero_mul, Real.exp_zero]
  change IntegrableOn (fun _ : Plane => (1 : ℝ)) A.val ↔ _
  simp

/-- For a measurable aperture `A` of finite area, positive wavenumber `k` and distance `z`,
at every planar point `x` the plane-wave field exists and is the ordinary aperture integral
with the same prefactor and damping parameter zero. This includes bounded apertures.

Sources: Derived here by dominated convergence applied to the Gaussian specialization of
KIT, *Fourier Optics*, Eq. (3.68). -/
lemma planeWaveField_of_measure_lt_top (A : Aperture) (k z : Positive) (x : Plane)
    (hA : volume A.val < ⊤) : planeWaveField A k z x = some (gaussianField A k z x 0) := by
  apply (planeWaveField_eq_some_iff ..).mpr
  unfold gaussianField
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact .of_forall fun ε => (show Continuous (integrand k z x ε) by
      unfold integrand; fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact .of_forall fun ξ => by
      rw [norm_integrand, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hε)) (sq_nonneg _)
  · exact integrableOn_const hA.ne
  · exact .of_forall fun ξ => (show Continuous (fun ε => integrand k z x ε ξ) by
      unfold integrand; fun_prop).continuousAt.continuousWithinAt

/-- For a bounded measurable aperture `A`, positive `k, z` and any planar observation point `x`,
the plane-wave field exists and equals the Fresnel integral with the Gaussian factor removed.

Sources: Derived here from the finite-area limit and finiteness of area on bounded planar sets. -/
lemma planeWaveField_of_isBounded (A : Aperture) (k z : Positive) (x : Plane)
    (hA : Bornology.IsBounded A.val) : planeWaveField A k z x = some (gaussianField A k z x 0) :=
  planeWaveField_of_measure_lt_top A k z x hA.measure_lt_top

end PhyslibExt.Optics.Fresnel
