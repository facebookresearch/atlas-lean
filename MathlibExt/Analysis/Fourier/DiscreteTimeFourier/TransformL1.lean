/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.DiscreteTimeFourier

/-! # Discrete-time Fourier transform of absolutely summable sequences -/

@[expose] public section

open Filter
open scoped lp

namespace MathlibExt.Analysis.Fourier.DiscreteTimeFourier

open MathlibExt.Analysis.FunctionalAnalysis.IntConvolution (l1Conv)
open MathlibExt.Analysis.WienerOneOverFWanted.Analysis.WienerOneOverF (InWienerAlgebra)

/-- **Discrete-time Fourier transform of an absolutely summable sequence.**
Let $x\in\ell^1(\mathbb Z;\mathbb C)$. Its discrete-time Fourier transform is
$X(\nu)=\sum_{n\in\mathbb Z}x_n e^{-2\pi i\nu n}$. The series is absolutely convergent,
and the finite partial sums converge in the supremum norm on the circle. The real-frequency
function is continuous and $1$-periodic, with $|X(\nu)|\le\|x\|_1$; on the unit circle it
belongs to the Wiener algebra. Its $n$-th Fourier coefficient is $x_{-n}$, and
$x_n=\int_0^1 X(\nu)e^{2\pi i\nu n}\,d\nu$ recovers the original sequence. For another
absolutely summable sequence $y$, their integer convolution is absolutely summable and its
transform is the pointwise product of their transforms.

Source: M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing* (2014),
Sections 3.4–3.4.3, equations (3.80), (3.82) and (3.96)–(3.97). -/
theorem discreteTimeFourierTransform_l1 (x : ℓ¹(ℤ, ℂ)) :
    HasSum (fun n : ℤ => x n • fourier (T := (1 : ℝ)) (-n)) (dtft x) ∧
    (∀ u : UnitAddCircle, Summable fun n : ℤ => ‖x n * fourier (-n) u‖) ∧
    (∀ ν : ℝ, dtft x (ν : UnitAddCircle) =
      ∑' n : ℤ, x n * Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * n)) ∧
    ‖dtft x‖ ≤ ‖x‖ ∧ Continuous (fun ν : ℝ => dtft x (ν : UnitAddCircle)) ∧
    Function.Periodic (fun ν : ℝ => dtft x (ν : UnitAddCircle)) 1 ∧
    InWienerAlgebra (dtft x) ∧ (∀ n : ℤ, fourierCoeff (dtft x) n = x (-n)) ∧
    (∀ n : ℤ, (∫ ν in (0 : ℝ)..1, dtft x (ν : UnitAddCircle) *
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * n)) = x n) ∧
    ∀ y : ℓ¹(ℤ, ℂ), dtft (l1Conv x y) = dtft x * dtft y :=
  ⟨hasSum_dtft x, summable_norm_dtft_term x, dtft_coe_real x, norm_dtft_le x,
    continuous_dtft_real x, periodic_dtft_real x, dtft_inWienerAlgebra x, fourierCoeff_dtft x,
    dtft_inversion x, dtft_l1Conv x⟩

end MathlibExt.Analysis.Fourier.DiscreteTimeFourier
