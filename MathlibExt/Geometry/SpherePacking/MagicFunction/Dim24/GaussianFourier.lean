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

/-- Fourier transform of the complex Gaussian on $\mathbb{R}^{24}$ [CKMRV, proof of Lemma 2.1]: for
$z \in \mathbb{C}$ with $\operatorname{Im} z > 0$ and $w \in \mathbb{R}^{24}$, the Fourier
transform $\mathcal{F}g(w) = \int g(x)\, e^{-2\pi i \langle x, w \rangle}\, dx$ of
$g(x) = e^{\pi i \lVert x \rVert^2 z}$ is
$\mathcal{F}g(w) = (i/z)^{12}\, e^{\pi i \lVert w \rVert^2 (-1/z)}$. -/
public theorem fourier_gaussian_pi_mul_I_mul₂₄ (z : ℂ) (hz : 0 < z.im) (w : ℝ²⁴) :
    𝓕 (fun x : ℝ²⁴ ↦ cexp ((π : ℂ) * I * (‖x‖ ^ 2 : ℝ) * z)) w =
      ((I : ℂ) / z) ^ 12 * cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z)) :=
  MathlibExt.Gaussian.fourier_gaussian_pi_mul_I_mul_even (k := 12) z hz w

/-- Fourier transform of the complex Gaussian on $\mathbb{R}^{24}$ in the form of [CKMRV, proof of
Lemma 2.1]: for $z \in \mathbb{C}$ with $\operatorname{Im} z > 0$ and $w \in \mathbb{R}^{24}$, the
Fourier transform $\mathcal{F}g(w) = \int g(x)\, e^{-2\pi i \langle x, w \rangle}\, dx$ of
$g(x) = e^{\pi i \lVert x \rVert^2 z}$ is
$\mathcal{F}g(w) = z^{-12}\, e^{\pi i \lVert w \rVert^2 (-1/z)}$. -/
public theorem fourier_gaussian_pi_mul_I_mul₂₄' (z : ℂ) (hz : 0 < z.im) (w : ℝ²⁴) :
    𝓕 (fun x : ℝ²⁴ ↦ cexp ((π : ℂ) * I * (‖x‖ ^ 2 : ℝ) * z)) w =
      (z ^ 12)⁻¹ * cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z)) := by
  rw [fourier_gaussian_pi_mul_I_mul₂₄ z hz w, I_div_pow_twelve]

/-- The Fourier transform of the complex Gaussian on $\mathbb{R}^{24}$, written as an integral
against the Fourier phase: for $w \in \mathbb{R}^{24}$ and $z \in \mathbb{C}$ with
$\operatorname{Im} z > 0$, the integral
$\int_{\mathbb{R}^{24}} e^{-2\pi i \langle x, w \rangle}\, e^{\pi i \lVert x \rVert^2 z}\, dx$
equals $(i/z)^{12}\, e^{\pi i \lVert w \rVert^2 (-1/z)}$. -/
public theorem integral_phase_gaussian_pi_mul_I_mul₂₄ (w : ℝ²⁴) (z : ℂ) (hz : 0 < z.im) :
    (∫ x : ℝ²⁴, cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * z)) =
      ((I : ℂ) / z) ^ 12 * cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z)) :=
  MathlibExt.Gaussian.integral_phase_gaussian_pi_mul_I_mul_even (k := 12) w z hz

/-- `integral_phase_gaussian_pi_mul_I_mul₂₄` with a constant factor: for $w \in \mathbb{R}^{24}$,
$z \in \mathbb{C}$ with $\operatorname{Im} z > 0$ and $c \in \mathbb{C}$, the integral
$\int_{\mathbb{R}^{24}} c\, e^{-2\pi i \langle x, w \rangle}\, e^{\pi i \lVert x \rVert^2 z}\, dx$
equals $c\, (i/z)^{12}\, e^{\pi i \lVert w \rVert^2 (-1/z)}$. -/
public theorem integral_const_mul_phase_gaussian_pi_mul_I_mul₂₄ (w : ℝ²⁴) (z : ℂ)
    (hz : 0 < z.im) (c : ℂ) :
    (∫ x : ℝ²⁴, c * (cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
        cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * z))) =
      c * (((I : ℂ) / z) ^ 12 * cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z))) :=
  by rw [MeasureTheory.integral_const_mul, integral_phase_gaussian_pi_mul_I_mul₂₄ w z hz]

/-- Fourier transform of the real Gaussian on $\mathbb{R}^{24}$: for real $s > 0$ and
$w \in \mathbb{R}^{24}$, the Fourier transform
$\mathcal{F}g(w) = \int g(v)\, e^{-2\pi i \langle v, w \rangle}\, dv$ of
$g(v) = e^{-\pi \lVert v \rVert^2 / s}$ is
$\mathcal{F}g(w) = s^{12}\, e^{-\pi \lVert w \rVert^2 s}$. -/
public theorem fourier_gaussian_norm_sq_div₂₄ (s : ℝ) (hs : 0 < s) (w : ℝ²⁴) :
    𝓕 (fun v : ℝ²⁴ ↦ cexp (-π * (‖v‖ ^ 2) / s)) w = (s ^ 12 : ℂ) * cexp (-π * (‖w‖ ^ 2) * s) :=
  MathlibExt.Gaussian.fourier_gaussian_norm_sq_div_even (k := 12) s hs w

/-- The Fourier transform of the real Gaussian on $\mathbb{R}^{24}$ as an integral against the
Fourier phase: for $w \in \mathbb{R}^{24}$ and real $s > 0$,
$\int_{\mathbb{R}^{24}} e^{-2\pi i \langle x, w \rangle}\, e^{-\pi \lVert x \rVert^2 / s}\, dx
= s^{12}\, e^{-\pi \lVert w \rVert^2 s}$. -/
public theorem integral_phase_gaussian₂₄ (w : ℝ²⁴) (s : ℝ) (hs : 0 < s) :
    (∫ x : ℝ²⁴, cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * cexp (-π * (‖x‖ ^ 2) / s)) =
      (s ^ 12 : ℂ) * cexp (-π * (‖w‖ ^ 2) * s) :=
  MathlibExt.Gaussian.integral_phase_gaussian_even (k := 12) w s hs

/-- For real $s > 0$, $\int_{\mathbb{R}^{24}} e^{-\pi \lVert x \rVert^2 / s}\, dx = s^{12}$. -/
public theorem integral_gaussian_rexp₂₄ (s : ℝ) (hs : 0 < s) :
    (∫ x : ℝ²⁴, rexp (-π * (‖x‖ ^ 2) / s)) = s ^ 12 :=
  MathlibExt.Gaussian.integral_gaussian_rexp_even (k := 12) s hs

/-- For real $s > 0$, the real Gaussian $x \mapsto e^{-\pi \lVert x \rVert^2 / s}$ is integrable
on $\mathbb{R}^{24}$ with respect to Lebesgue measure. -/
public theorem integrable_gaussian_rexp₂₄ (s : ℝ) (hs : 0 < s) :
    Integrable (fun x : ℝ²⁴ ↦ rexp (-π * (‖x‖ ^ 2) / s)) (volume : Measure ℝ²⁴) :=
  MathlibExt.Gaussian.integrable_gaussian_rexp_even (k := 12) s hs

/-- For real $t > 0$, $\int_{\mathbb{R}^{24}} e^{-\pi t \lVert x \rVert^2}\, dx = (1/t)^{12}$. -/
public theorem integral_rexp_neg_pi_mul_sq_norm₂₄ (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ²⁴, rexp (-π * t * (‖x‖ ^ 2))) = (1 / t) ^ 12 := by
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    integral_gaussian_rexp₂₄ (1 / t) (one_div_pos.2 ht)

end

end MathlibExt.Geometry.SpherePacking.Dim24
