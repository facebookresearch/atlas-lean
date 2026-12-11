/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.L2Space

public section

open MeasureTheory
open scoped FourierTransform

noncomputable section

namespace InformationTheory

def calderonAdmissibilityConstant (ψ : ℝ → ℂ) : ℝ :=
  ∫ ω : ℝ, ‖𝓕 ψ (ω / (2 * Real.pi))‖ ^ 2 / |ω|

def waveletAtom (ψ : ℝ → ℂ) (u : ℝ) (s : {s : ℝ // 0 < s}) (t : ℝ) : ℂ :=
  (Real.sqrt s.1)⁻¹ • ψ ((t - u) / s.1)

/-- **Continuous wavelet transform and Calderón admissibility.**
Let `ψ : ℝ → ℂ` be Lebesgue integrable, belong to `L²`, and have `L²` norm one.
Its angular-frequency Fourier transform is
`ψ̂(ω) = ∫ t, ψ(t) exp(-iωt) dt = 𝓕 ψ (ω / (2π))`, using Mathlib's hertz convention.
Its Calderón constant is `Cψ = ∫ ω, ‖ψ̂(ω)‖² / |ω|`.
Admissibility means that this nonnegative integrand is integrable and `0 < Cψ`;
integrability expresses the finiteness condition. Total division assigns the integrand
the value zero at `ω = 0`.

For a real shift `u` and a positive scale `s`, the atom is
`ψ_{u,s}(t) = s^(-1/2) ψ((t-u)/s)`.
The continuous wavelet transform is the map on complex `L²` signals, real shifts,
and positive scales defined by
`Wψ f(u,s) = ∫ t, f(t) conjugate(ψ_{u,s}(t)) dt`.
Signals are represented by `Lp ℂ 2 volume`, and every integral uses Lebesgue measure.

Source: A. Grossmann and J. Morlet, "Decomposition of Hardy functions into square
integrable wavelets of constant shape", *SIAM Journal on Mathematical Analysis*
15(4) (1984), 723–736, §2. https://doi.org/10.1137/0515056

Source: I. Daubechies, *Ten Lectures on Wavelets*, SIAM, 1992, §2.4,
equations (2.4.1)–(2.4.5). https://doi.org/10.1137/1.9781611970104

Source: S. Mallat, *A Wavelet Tour of Signal Processing*, 3rd ed., Academic Press,
2009, §4.3.1. -/
def_wanted continuousWaveletTransform (ψ : ℝ → ℂ)
    (hL1 : Integrable ψ (volume : Measure ℝ))
    (hL2 : MemLp ψ 2 (volume : Measure ℝ))
    (hNorm : eLpNorm ψ 2 (volume : Measure ℝ) = 1)
    (hCalderon : Integrable
      (fun ω : ℝ => ‖𝓕 ψ (ω / (2 * Real.pi))‖ ^ 2 / |ω|) (volume : Measure ℝ))
    (hCalderonPos : 0 < calderonAdmissibilityConstant ψ) :
    { W : Lp ℂ 2 (volume : Measure ℝ) → ℝ → {s : ℝ // 0 < s} → ℂ //
      ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (u : ℝ) (s : {s : ℝ // 0 < s}),
        W f u s = ∫ t : ℝ, f t * star (waveletAtom ψ u s t) }

end InformationTheory
