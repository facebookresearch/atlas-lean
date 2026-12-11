/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
import MathlibExt.Analysis.SpecialFunctions.Gaussian.EvenDimFourier

/-!
# Gaussian Fourier transforms in dimension 24

The eigenfunction arguments of Cohn, Kumar, Miller, Radchenko and Viazovska [CKMRV] use the
Fourier transform of the Gaussian `x ↦ e^{πi‖x‖² z}` on `ℝ²⁴` for `Im z > 0`
[CKMRV, proof of Lemma 2.1]:

`𝓕 (x ↦ e^{πi‖x‖² z}) (ξ) = (i/z)¹² e^{πi‖ξ‖² (-1/z)} = z⁻¹² e^{πi‖ξ‖² (-1/z)}`,

together with the real Gaussian `x ↦ e^{-π‖x‖²/s}`, whose Fourier transform is
`s¹² e^{-π‖ξ‖² s}` and whose integral is `s¹²`. We specialize the even-dimensional statements of
`MathlibExt.Gaussian` to `EuclideanSpace ℝ (Fin 24)`.

## Main statements

* `fourier_gaussian_pi_mul_I_mul₂₄`, `fourier_gaussian_pi_mul_I_mul₂₄'`: the Fourier transform of
  `x ↦ e^{πi‖x‖² z}`.
* `integral_phase_gaussian_pi_mul_I_mul₂₄`, `integral_const_mul_phase_gaussian_pi_mul_I_mul₂₄`:
  the same, written as an integral against the Fourier phase.
* `fourier_gaussian_norm_sq_div₂₄`, `integral_phase_gaussian₂₄`: the real Gaussian
  `x ↦ e^{-π‖x‖²/s}`.
* `integral_gaussian_rexp₂₄`, `integrable_gaussian_rexp₂₄`, `integral_rexp_neg_pi_mul_sq_norm₂₄`:
  integrals of real Gaussians.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Sections 2 and 3.
-/

open MathlibExt.Gaussian

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped FourierTransform RealInnerProductSpace
open Complex Real MeasureTheory

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

noncomputable section

/-- `(i/z)¹² = z⁻¹²`, since `i¹² = 1`. -/
private lemma I_div_pow_twelve (z : ℂ) : (I / z) ^ 12 = (z ^ 12)⁻¹ := by
  rw [div_pow, show I ^ 12 = (I ^ 4) ^ 3 by ring, Complex.I_pow_four, one_pow, one_div]

/-- Fourier transform of the complex Gaussian on `ℝ²⁴` [CKMRV, proof of Lemma 2.1]: for
`Im z > 0`, the Fourier transform of `x ↦ e^{πi‖x‖² z}` at `w` is `(i/z)¹² e^{πi‖w‖² (-1/z)}`. -/
public theorem fourier_gaussian_pi_mul_I_mul₂₄ (z : ℂ) (hz : 0 < z.im) (w : ℝ²⁴) :
    𝓕 (fun x : ℝ²⁴ ↦ cexp ((π : ℂ) * I * (‖x‖ ^ 2 : ℝ) * z)) w =
      ((I : ℂ) / z) ^ 12 * cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z)) :=
  MathlibExt.Gaussian.fourier_gaussian_pi_mul_I_mul_even (k := 12) z hz w

/-- Fourier transform of the complex Gaussian on `ℝ²⁴` in the form of [CKMRV, proof of
Lemma 2.1]: for `Im z > 0`, the Fourier transform of `x ↦ e^{πi‖x‖² z}` at `w` is
`z⁻¹² e^{πi‖w‖² (-1/z)}`. -/
public theorem fourier_gaussian_pi_mul_I_mul₂₄' (z : ℂ) (hz : 0 < z.im) (w : ℝ²⁴) :
    𝓕 (fun x : ℝ²⁴ ↦ cexp ((π : ℂ) * I * (‖x‖ ^ 2 : ℝ) * z)) w =
      (z ^ 12)⁻¹ * cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z)) := by
  rw [fourier_gaussian_pi_mul_I_mul₂₄ z hz w, I_div_pow_twelve]

/-- The Fourier transform of the complex Gaussian on `ℝ²⁴`, written as an integral against the
Fourier phase: for `Im z > 0`,
`∫ e^{-2πi⟪x, w⟫} e^{πi‖x‖² z} dx = (i/z)¹² e^{πi‖w‖² (-1/z)}`. -/
public theorem integral_phase_gaussian_pi_mul_I_mul₂₄ (w : ℝ²⁴) (z : ℂ) (hz : 0 < z.im) :
    (∫ x : ℝ²⁴, cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * z)) =
      ((I : ℂ) / z) ^ 12 * cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z)) :=
  MathlibExt.Gaussian.integral_phase_gaussian_pi_mul_I_mul_even (k := 12) w z hz

/-- `integral_phase_gaussian_pi_mul_I_mul₂₄` with a constant factor `c`: for `Im z > 0`,
`∫ c (e^{-2πi⟪x, w⟫} e^{πi‖x‖² z}) dx = c ((i/z)¹² e^{πi‖w‖² (-1/z)})`. -/
public theorem integral_const_mul_phase_gaussian_pi_mul_I_mul₂₄ (w : ℝ²⁴) (z : ℂ)
    (hz : 0 < z.im) (c : ℂ) :
    (∫ x : ℝ²⁴, c * (cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
        cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * z))) =
      c * (((I : ℂ) / z) ^ 12 * cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z))) :=
  by rw [MeasureTheory.integral_const_mul, integral_phase_gaussian_pi_mul_I_mul₂₄ w z hz]

/-- Fourier transform of the real Gaussian on `ℝ²⁴`: for `s > 0`, the Fourier transform of
`v ↦ e^{-π‖v‖²/s}` at `w` is `s¹² e^{-π‖w‖² s}`. -/
public theorem fourier_gaussian_norm_sq_div₂₄ (s : ℝ) (hs : 0 < s) (w : ℝ²⁴) :
    𝓕 (fun v : ℝ²⁴ ↦ cexp (-π * (‖v‖ ^ 2) / s)) w = (s ^ 12 : ℂ) * cexp (-π * (‖w‖ ^ 2) * s) :=
  MathlibExt.Gaussian.fourier_gaussian_norm_sq_div_even (k := 12) s hs w

/-- The Fourier transform of the real Gaussian on `ℝ²⁴` as an integral against the Fourier
phase: for `s > 0`, `∫ e^{-2πi⟪x, w⟫} e^{-π‖x‖²/s} dx = s¹² e^{-π‖w‖² s}`. -/
public theorem integral_phase_gaussian₂₄ (w : ℝ²⁴) (s : ℝ) (hs : 0 < s) :
    (∫ x : ℝ²⁴, cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * cexp (-π * (‖x‖ ^ 2) / s)) =
      (s ^ 12 : ℂ) * cexp (-π * (‖w‖ ^ 2) * s) :=
  MathlibExt.Gaussian.integral_phase_gaussian_even (k := 12) w s hs

/-- For `s > 0`, `∫ e^{-π‖x‖²/s} dx = s¹²` over `ℝ²⁴`. -/
public theorem integral_gaussian_rexp₂₄ (s : ℝ) (hs : 0 < s) :
    (∫ x : ℝ²⁴, rexp (-π * (‖x‖ ^ 2) / s)) = s ^ 12 :=
  MathlibExt.Gaussian.integral_gaussian_rexp_even (k := 12) s hs

/-- For `s > 0`, the real Gaussian `x ↦ e^{-π‖x‖²/s}` is integrable on `ℝ²⁴`. -/
public theorem integrable_gaussian_rexp₂₄ (s : ℝ) (hs : 0 < s) :
    Integrable (fun x : ℝ²⁴ ↦ rexp (-π * (‖x‖ ^ 2) / s)) (volume : Measure ℝ²⁴) :=
  MathlibExt.Gaussian.integrable_gaussian_rexp_even (k := 12) s hs

/-- For `t > 0`, `∫ e^{-πt‖x‖²} dx = (1/t)¹²` over `ℝ²⁴`. -/
public theorem integral_rexp_neg_pi_mul_sq_norm₂₄ (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ²⁴, rexp (-π * t * (‖x‖ ^ 2))) = (1 / t) ^ 12 := by
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    integral_gaussian_rexp₂₄ (1 / t) (one_div_pos.2 ht)

end

end MathlibExt.Geometry.SpherePacking.Dim24
