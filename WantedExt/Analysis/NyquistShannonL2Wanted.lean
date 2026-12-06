/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import MathlibExt.Analysis.Fourier.AddCircle.FourierUniqueness

@[expose] public section

namespace MathlibExt.Analysis.Fourier.NyquistShannonL2Wanted

open MeasureTheory Set
open scoped FourierTransform

/-- The inverse Fourier integral on the band, with the positive exponential convention. -/
noncomputable def bandLimitedSignal (B : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ ξ in -B..B, g ξ * Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I)

/-- The cardinal sinc summand associated with the sample at time `nT`. -/
noncomputable def sincSampleTerm (B T : ℝ) (g : ℝ → ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  bandLimitedSignal B g ((n : ℝ) * T) *
    (Real.sinc (Real.pi * (t - (n : ℝ) * T) / T) : ℂ)

/-- **Nyquist–Shannon sampling for square-integrable spectra.** For positive bandwidth `B`
and spacing `T` with `2 * B * T ≤ 1`, the inverse band integral is a continuous representative
of an `L²(ℝ)` signal with spectrum equal to the zero extension of `g`. Its samples are
square-summable with the weighted energy identity; equal samples determine the spectrum almost
everywhere and the continuous signal everywhere. The cardinal series converges absolutely at
every real time, and its symmetric partial sums converge uniformly on all of `ℝ`.
The critical sampling rate is included. Every `L²(ℝ)` signal whose spectrum vanishes almost
everywhere outside the band agrees almost everywhere with this inverse-integral representative.
The `Ioc` convention differs from the closed band only by a Lebesgue-null endpoint;
`MemLp` includes almost-everywhere strong measurability, and `Real.sinc 0 = 1`.

Source: Vetterli, Kovačević and Goyal, *Foundations of Signal Processing* (2014, v1.1),
§5.4.2, Definitions 5.12–5.13 and Theorems 5.14–5.15; §4.5.2, Theorems 4.14–4.15. -/
public theorem_wanted nyquistShannon_sampling_l2 {B T : ℝ} {g : ℝ → ℂ}
    (hB : 0 < B) (hT : 0 < T) (hBT : 2 * B * T ≤ 1)
    (hg : MemLp g 2 (volume.restrict (Ioc (-B) B))) :
    Continuous (bandLimitedSignal B g) ∧
    (∃ x : Lp ℂ 2 (volume : Measure ℝ),
      ((x : ℝ → ℂ) =ᵐ[volume] bandLimitedSignal B g) ∧
      ((𝓕 x : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] (Ioc (-B) B).indicator g) ∧
    (Summable (fun n : ℤ => ‖bandLimitedSignal B g ((n : ℝ) * T)‖ ^ 2) ∧
      (∫ ξ in -B..B, ‖g ξ‖ ^ 2) =
        T * ∑' n : ℤ, ‖bandLimitedSignal B g ((n : ℝ) * T)‖ ^ 2) ∧
    (∀ g' : ℝ → ℂ, MemLp g' 2 (volume.restrict (Ioc (-B) B)) →
      (∀ n : ℤ, bandLimitedSignal B g ((n : ℝ) * T) =
        bandLimitedSignal B g' ((n : ℝ) * T)) →
      (g =ᵐ[volume.restrict (Ioc (-B) B)] g') ∧
        bandLimitedSignal B g = bandLimitedSignal B g') ∧
    (∀ t : ℝ, Summable (fun n : ℤ => ‖sincSampleTerm B T g n t‖) ∧
      bandLimitedSignal B g t = ∑' n : ℤ, sincSampleTerm B T g n t) ∧
    TendstoUniformly
      (fun N : ℕ => fun t : ℝ =>
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sincSampleTerm B T g n t)
      (bandLimitedSignal B g) Filter.atTop ∧
    (∀ x : Lp ℂ 2 (volume : Measure ℝ),
      (∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ Icc (-B) B → (𝓕 x) ξ = 0) →
      (x : ℝ → ℂ) =ᵐ[volume] bandLimitedSignal B (𝓕 x : Lp ℂ 2 volume))

end MathlibExt.Analysis.Fourier.NyquistShannonL2Wanted
