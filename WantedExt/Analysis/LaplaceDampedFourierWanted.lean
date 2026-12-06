/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Fourier.FourierTransform
public import MathlibExt.Analysis.LaplaceTransform.Basic

@[expose] public section

namespace MathlibExt.Analysis.LaplaceDampedFourierWanted

open MeasureTheory
open scoped FourierTransform Real

/-- **The one-sided Laplace transform as a damped Fourier transform.** For a signal in a
complex Banach space and any real damping `σ`, integrability of its zero-extended damped
signal `g` implies convergence on `s.re = σ` and the identity
`laplace x (σ + (2πξ)i) = 𝓕 g ξ`. The transform on this line is bounded by `∫ t, ‖g t‖`
and continuous in `ξ`.

Source: M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*,
Cambridge University Press, 2014, free version v1.1, §4.4.6, Definition 4.12 and (4.90),
p. 379. We adapt the source's two-sided transform by extending the damped signal by zero
outside `(0, ∞)` and use `ω = 2πξ` for Mathlib's Fourier normalization. No positivity
condition on `σ` is required; the identity holds on the line itself. -/
public theorem_wanted hasLaplace_damped_fourier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {x : ℝ → E} {σ : ℝ}
    (hx : Integrable ((Set.Ioi 0).indicator (fun t : ℝ ↦ Real.exp (-σ * t) • x t))) :
    let g := (Set.Ioi 0).indicator (fun t : ℝ ↦ Real.exp (-σ * t) • x t)
    let s (ξ : ℝ) := (σ : ℂ) + ↑(2 * π * ξ) * Complex.I
    (∀ z : ℂ, z.re = σ → LaplaceConvergent x z) ∧
      (∀ ξ : ℝ, HasLaplace x (s ξ) (𝓕 g ξ)) ∧
      (∀ ξ : ℝ, ‖laplace x (s ξ)‖ ≤ ∫ t : ℝ, ‖g t‖) ∧
      Continuous (fun ξ : ℝ ↦ laplace x (s ξ))

end MathlibExt.Analysis.LaplaceDampedFourierWanted
