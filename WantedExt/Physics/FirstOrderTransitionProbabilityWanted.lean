/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter
open scoped Topology

namespace WantedExt.Physics

public noncomputable def firstOrderTransitionKernel (t x : ℝ) : ℝ :=
  t ^ 2 * Real.sinc (x * t / 2) ^ 2

/-- **Long-time limit of the first-order transition probability.** For positive real time `t`,
let `Fₜ(x) = t² sinc(xt/2)²`, with the unnormalized sinc function taking value `1` at zero.
Then `Fₜ(x) = ‖∫₀ᵗ exp(i x s) ds‖²`, `Fₜ(0) = t²`, and, for `x ≠ 0`,
`Fₜ(x) = sin(xt/2)² / (x/2)²`. Its real Lebesgue integral is `2πt`.
For every real-valued, Lebesgue-integrable spectral weight `g` continuous at the real resonance
`ω₀`, `(1/t) ∫ g(ω) Fₜ(ω - ω₀) dω → 2π g(ω₀)` as real `t → +∞`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, California Institute of Technology, online edition,
Sections 9-5 and 9-6. -/
public theorem_wanted firstOrderTransitionProbability_longTime :
    (∀ (t : ℝ), 0 < t →
      (∀ (x : ℝ), firstOrderTransitionKernel t x =
        ‖∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((x * s : ℝ) : ℂ))‖ ^ 2) ∧
      firstOrderTransitionKernel t 0 = t ^ 2 ∧
      (∀ (x : ℝ), x ≠ 0 → firstOrderTransitionKernel t x =
        Real.sin (x * t / 2) ^ 2 / (x / 2) ^ 2) ∧
      (∫ x : ℝ, firstOrderTransitionKernel t x) = 2 * Real.pi * t) ∧
    (∀ (g : ℝ → ℝ) (ω₀ : ℝ), Integrable g volume → ContinuousAt g ω₀ →
      Tendsto (fun t : ℝ => (1 / t) * ∫ ω : ℝ, g ω * firstOrderTransitionKernel t (ω - ω₀))
        atTop (𝓝 (2 * Real.pi * g ω₀)))

end WantedExt.Physics
