/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet

/-!
# Moments of the Ott–Antonsen angular density

For a complex parameter `α` of norm strictly less than one, the normalized angular density in
Eq. (8) is nonnegative, has mass one over a full period and has first moment `conj α` against
`exp (θ * I)`. The rational form of Eq. (8) gives nonnegativity, and the disk Poisson formula for
the constant and identity maps gives the two moments.

## References

* Edward Ott and Thomas M. Antonsen, *Low dimensional behavior of large systems of globally
  coupled oscillators*, Chaos 18 (2008), 037113-1–037113-6, https://doi.org/10.1063/1.2930766.
  See §II, the angular normalization (p. 037113-2); §III, Eq. (5) and the Fourier expansion
  before Eq. (6) (p. 037113-2), and Eqs. (7)–(8) (p. 037113-3).
* The disk Poisson formula is `DiffContOnCl.circleAverage_poissonKernel_smul` in Mathlib;
  `MathlibExt.Analysis.Complex.PoissonIntegralDirichlet` supplies the formula on a circle and the
  constant average of the kernel.
-/

open Complex MeasureTheory

namespace WantedExt.Biology.Neuroscience.OttAntonsenWanted

@[expose] public section

/-- The Poisson-kernel density of Eq. (8) (the density `f / g` on the ansatz manifold):
Mathlib's Poisson kernel of the unit disk at the point `ᾱ`, evaluated at `e^{iθ}`, divided by
`2π`. It equals `(1 - |α|²) / (2π |1 - α e^{iθ}|²)`, since `|e^{iθ} - ᾱ| = |1 - α e^{iθ}|`, and
`(1 - |α|²) / (2π ((1 - |α|)² + 4 |α| sin² ((θ - ψ)/2)))` for `α = |α| e^{-iψ}`. -/
noncomputable def poissonDensity (α : ℂ) (θ : ℝ) : ℝ :=
  poissonKernel 0 ((starRingEnd ℂ) α) (exp (θ * I)) / (2 * Real.pi)

end

end WantedExt.Biology.Neuroscience.OttAntonsenWanted

namespace Domains.Biology.Neuroscience.OttAntonsenDensity

open WantedExt.Biology.Neuroscience.OttAntonsenWanted (poissonDensity)

/-- **Rational form of the Ott–Antonsen density.** Its numerator is one minus the squared
modulus of `α`, and its denominator is `2π` times the squared modulus of `1 - α e^{iθ}`. -/
public theorem poissonDensity_eq_div_norm_sq (α : ℂ) (θ : ℝ) :
    poissonDensity α θ = (1 - ‖α‖ ^ 2) / (2 * Real.pi * ‖1 - α * exp (θ * I)‖ ^ 2) := by
  let z := exp (θ * I)
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I θ
  have hθ : z ∈ Metric.sphere (0 : ℂ) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hnorm : ‖z - (starRingEnd ℂ) α‖ = ‖1 - α * z‖ := by
    have hunit : (starRingEnd ℂ) z * z = 1 := by
      simp [Complex.conj_mul', hz]
    calc
      ‖z - (starRingEnd ℂ) α‖ = ‖(starRingEnd ℂ) (z - (starRingEnd ℂ) α)‖ :=
        (norm_conj _).symm
      _ = ‖((starRingEnd ℂ) z - α) * z‖ := by simp [hz]
      _ = ‖1 - α * z‖ := by rw [sub_mul, hunit]
  unfold poissonDensity
  change poissonKernel 0 ((starRingEnd ℂ) α) z / (2 * Real.pi) = _
  rw [poissonKernel_eq_of_mem_sphere hθ, sub_zero, norm_conj, one_pow, hnorm, div_div,
    mul_comm (2 * Real.pi)]

end Domains.Biology.Neuroscience.OttAntonsenDensity

namespace WantedExt.Biology.Neuroscience.OttAntonsenWanted

open Domains.Biology.Neuroscience.OttAntonsenDensity (poissonDensity_eq_div_norm_sq)

/-- **Density and order-parameter moment** (Ott and Antonsen 2008, Eqs. (7)–(8)). For `‖α‖ < 1`
the density `poissonDensity α` is nonnegative, has integral `1` over `[0, 2π]`, and its first
moment `∫_0^{2π} poissonDensity α θ e^{iθ} dθ` equals `ᾱ`. The sentence after Eq. (8) prints
`∫ dθ f = g(ω)/2π`; the unit mass of `f / g` stated here follows instead from Section II's
normalization `∫_0^{2π} f dθ = g(ω)` and from the constant coefficient `g(ω)/(2π)` of the Fourier
expansion of `f` before Eq. (6), whose other modes integrate to zero over `[0, 2π]`.

Source: Ott and Antonsen (2008), Section II, the Fourier expansion before Eq. (6), and
Eqs. (7)–(8). -/
public theorem poissonDensity_moments (α : ℂ) (hα : ‖α‖ < 1) :
    (∀ θ, 0 ≤ poissonDensity α θ) ∧ ∫ θ in (0 : ℝ)..2 * Real.pi, poissonDensity α θ = 1 ∧
      ∫ θ in (0 : ℝ)..2 * Real.pi, (poissonDensity α θ : ℂ) * exp (θ * I) = (starRingEnd ℂ) α := by
  have hball : (starRingEnd ℂ) α ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_iff_norm] using hα
  have hcircle (θ : ℝ) : circleMap (0 : ℂ) 1 θ = exp (θ * I) := by
    simp [circleMap]
  refine ⟨?_, ?_, ?_⟩
  · intro θ
    rw [poissonDensity_eq_div_norm_sq]
    refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
    nlinarith [mul_nonneg (norm_nonneg α) (sub_nonneg.mpr hα.le)]
  · simp_rw [poissonDensity, div_eq_inv_mul, intervalIntegral.integral_const_mul]
    simpa only [Real.circleAverage_def, smul_eq_mul, hcircle] using
      circleAverage_poissonKernel hball
  · have hid : DiffContOnCl ℂ id (Metric.ball (0 : ℂ) 1) :=
      differentiable_id.diffContOnCl
    have h := hid.circleAverage_poissonKernel_smul hball
    rw [Real.circleAverage_def, ← intervalIntegral.integral_smul] at h
    simpa only [Pi.smul_apply', id_eq, hcircle, poissonDensity, div_eq_inv_mul,
      Complex.real_smul, ofReal_mul, mul_assoc] using h

end WantedExt.Biology.Neuroscience.OttAntonsenWanted
