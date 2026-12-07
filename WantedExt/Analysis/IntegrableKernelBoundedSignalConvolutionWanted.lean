/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib

open MeasureTheory Set

@[expose] public section

namespace MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolutionWanted

/-- **Convolution of an integrable kernel with a bounded signal** (Vetterli, Kovačević and
Goyal, *Foundations of Signal Processing*, Cambridge University Press, 2014, Section 4.3,
Theorem 4.8 on BIBO stability; `https://fourierandwavelets.org/FSP_v1.1_2014.pdf`).

Let `𝕜` be `ℝ` or `ℂ` (as `RCLike 𝕜`) and `F` a Banach space over `𝕜`. Let `h : ℝ → 𝕜`
be Lebesgue integrable and `u : ℝ → F` almost-everywhere strongly measurable with
`‖u t‖ ≤ K` for almost every `t`. Then the Bochner convolution
`(h * u) t = ∫ τ, h τ • u (t - τ)` is defined at every `t` with
`‖(h * u) t‖ ≤ (∫ τ, ‖h τ‖) * K`, so `u ↦ h * u` is bounded-input bounded-output
stable with gain at most `‖h‖₁`; it is uniformly continuous; it is unchanged when `h`
or `u` is modified on a null set; it is linear in `u` and commutes with time shifts;
and when `h` vanishes almost everywhere on `(-∞, 0)`, `(h * u) t` depends only on the
values of `u` on `(-∞, t]`.

"Strongly measurable" is stated as `AEStronglyMeasurable` (the almost-everywhere sense,
stable under almost-everywhere equality, as the independence-of-representatives clause
requires). -/
theorem_wanted integrable_kernel_bounded_signal_convolution
    {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (h : ℝ → 𝕜) (u : ℝ → F) (K : ℝ)
    (hh : Integrable h volume)
    (hu : AEStronglyMeasurable u volume)
    (hK : ∀ᵐ t ∂volume, ‖u t‖ ≤ K) :
    (∀ t : ℝ, Integrable (fun τ => h τ • u (t - τ)) volume)
      ∧ (∀ t : ℝ, ‖∫ τ, h τ • u (t - τ) ∂volume‖ ≤ (∫ τ, ‖h τ‖ ∂volume) * K)
      ∧ UniformContinuous (fun t => ∫ τ, h τ • u (t - τ) ∂volume)
      ∧ (∀ (h' : ℝ → 𝕜) (u' : ℝ → F), h =ᵐ[volume] h' → u =ᵐ[volume] u' →
          ∀ t : ℝ, (∫ τ, h τ • u (t - τ) ∂volume)
            = ∫ τ, h' τ • u' (t - τ) ∂volume)
      ∧ (∀ (c : 𝕜) (u₁ u₂ : ℝ → F) (K₁ K₂ : ℝ),
          AEStronglyMeasurable u₁ volume → (∀ᵐ t ∂volume, ‖u₁ t‖ ≤ K₁) →
          AEStronglyMeasurable u₂ volume → (∀ᵐ t ∂volume, ‖u₂ t‖ ≤ K₂) →
          ∀ t : ℝ, (∫ τ, h τ • (c • u₁ + u₂) (t - τ) ∂volume)
            = c • (∫ τ, h τ • u₁ (t - τ) ∂volume)
              + ∫ τ, h τ • u₂ (t - τ) ∂volume)
      ∧ (∀ (s t : ℝ), (∫ τ, h τ • u (t - τ - s) ∂volume)
          = ∫ τ, h τ • u (t - s - τ) ∂volume)
      ∧ ((∀ᵐ τ ∂(volume.restrict (Iio (0 : ℝ))), h τ = 0) →
          ∀ (t : ℝ) (u' : ℝ → F),
            (∀ᵐ σ ∂(volume.restrict (Iic t)), u σ = u' σ) →
            (∫ τ, h τ • u (t - τ) ∂volume) = ∫ τ, h τ • u' (t - τ) ∂volume)

end MathlibExt.Analysis.IntegrableKernelBoundedSignalConvolutionWanted
