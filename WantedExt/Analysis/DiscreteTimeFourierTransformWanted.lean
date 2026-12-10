/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import MathlibExt.Analysis.FunctionalAnalysis.IntConvolution
public import WantedExt.Analysis.WienerLevyWanted

/-! # Discrete-time Fourier transform of absolutely summable sequences -/

@[expose] public section

namespace MathlibExt.Analysis.DiscreteTimeFourierTransformWanted

open Filter
open MathlibExt.Analysis.FunctionalAnalysis.IntConvolution
open MathlibExt.Analysis.WienerLevyWanted.Analysis.WienerLevy
open scoped lp

/-- The discrete-time Fourier transform at normalized real frequency. -/
noncomputable def dtft (x : ℓ¹(ℤ, ℂ)) (ν : ℝ) : ℂ :=
  ∑' n : ℤ, x n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ν * n)

/-- The discrete-time Fourier transform at angular frequency. -/
noncomputable def angularDtft (x : ℓ¹(ℤ, ℂ)) (ω : ℝ) : ℂ :=
  ∑' n : ℤ, x n * Complex.exp (-Complex.I * ω * n)

/-- **Discrete-time Fourier transform of absolutely summable sequences.**
For a complex sequence on all integers in `ℓ¹`, the defining series converges
absolutely at every real frequency and uniformly over all real frequencies.
Its sum is bounded by the `ℓ¹` norm, continuous, and `1`-periodic, and the
corresponding continuous map on `AddCircle 1` lies in the Wiener algebra.
Integration against the positive exponential recovers each coordinate;
with the negative-exponent Fourier-coefficient convention its coefficient
at `n` is `x (-n)`. The transform determines the sequence and takes integer
convolution to pointwise multiplication. Uniform convergence uses the net
of finite subsets of `ℤ`.

At angular frequency `ω = 2 * π * ν`, the same transform has period `2 * π`
and inversion over `[-π, π]` with normalization `1 / (2 * π)`.

Source: M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal
Processing*, Cambridge University Press, 2014, free version v1.1, §3.4,
equations (3.80a–b), (3.82a–b), and (3.96–97), pp. 218–219 and 224.
https://fourierandwavelets.org/FSP_v1.1_2014.pdf -/
theorem_wanted dtft_of_absolutely_summable (x : ℓ¹(ℤ, ℂ)) :
    (∀ ν : ℝ, Summable fun n : ℤ =>
      ‖x n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ν * n)‖) ∧
    TendstoUniformly
      (fun s : Finset ℤ => fun ν : ℝ =>
        ∑ n ∈ s, x n * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ν * n))
      (dtft x) atTop ∧
    (∀ ν : ℝ, ‖dtft x ν‖ ≤ ‖x‖) ∧
    Continuous (dtft x) ∧
    Function.Periodic (dtft x) 1 ∧
    (∃ F : C(AddCircle (1 : ℝ), ℂ),
      (∀ ν : ℝ, F (ν : AddCircle (1 : ℝ)) = dtft x ν) ∧
      InWienerAlgebra F ∧
      (∀ n : ℤ, fourierCoeff F n = x (-n))) ∧
    (∀ n : ℤ, x n = ∫ ν in (0 : ℝ)..1,
      dtft x ν * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ν * n)) ∧
    (∀ y : ℓ¹(ℤ, ℂ), dtft y = dtft x → y = x) ∧
    (∀ h : ℓ¹(ℤ, ℂ),
      Memℓp (intConv (h : ℤ → ℂ) (x : ℤ → ℂ)) 1 ∧
      (∀ n : ℤ, Summable fun k : ℤ => h k * x (n - k)) ∧
      (∀ n : ℤ, l1Conv h x n = intConv (h : ℤ → ℂ) (x : ℤ → ℂ) n) ∧
      (∀ ν : ℝ, dtft (l1Conv h x) ν = dtft h ν * dtft x ν)) ∧
    (∀ ω : ℝ, angularDtft x ω = dtft x (ω / (2 * Real.pi))) ∧
    Function.Periodic (angularDtft x) (2 * Real.pi) ∧
    (∀ n : ℤ, x n = (1 / (2 * Real.pi)) •
      ∫ ω in -Real.pi..Real.pi, angularDtft x ω * Complex.exp (Complex.I * ω * n))

end MathlibExt.Analysis.DiscreteTimeFourierTransformWanted
