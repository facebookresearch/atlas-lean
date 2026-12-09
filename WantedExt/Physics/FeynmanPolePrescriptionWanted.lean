/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

open MeasureTheory Filter Topology

namespace WantedExt.Physics

/-- **Feynman's pole prescription.** Let `E > 0` be real and set `Eδ = E - I * δ`.
For every real `δ` with `0 < δ < E` and every real time `t`, the function
`p ↦ exp (-I * p * t) / (p ^ 2 - Eδ ^ 2)` is Lebesgue integrable on the real line, and
its integral divided by `2 * π` is `-I / (2 * Eδ) * exp (-I * Eδ * |t|)`.
As `δ → 0⁺`, these normalized integrals tend to
`-I / (2 * E) * exp (-I * E * |t|)` pointwise and uniformly on every bounded set of real
times, but do not converge uniformly on the whole real line.

Pole selection is expressed by the unique denominator zero in each open half-plane:
`Eδ`, with real part `E` and imaginary part `-δ`, lies below the real axis, and `-Eδ`,
with real part `-E` and imaginary part `δ`, lies above it. For `t > 0` the integral has
phase factor `exp (-I * Eδ * t)` and limiting phase `exp (-I * E * t)`; for `t < 0` it has
phase factor `exp (I * Eδ * t)` and limiting phase `exp (I * E * t)`.

Source: R. P. Feynman, *The Theory of Positrons*, Physical Review 76 (1949), 749–759,
Section 6, Eqs. (31)–(33), p. 757; the kernel of Eq. (17), p. 752.
https://doi.org/10.1103/PhysRev.76.749. -/
public theorem_wanted feynman_polePrescription {E : ℝ} (hE : 0 < E) :
    let energy : ℝ → ℂ := fun δ => (E : ℂ) - Complex.I * (δ : ℂ)
    let integrand : ℝ → ℝ → ℝ → ℂ := fun δ t p =>
      Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) / ((p : ℂ) ^ 2 - energy δ ^ 2)
    let K : ℝ → ℝ → ℂ := fun δ t => (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ, integrand δ t p
    let K₀ : ℝ → ℂ := fun t =>
      -Complex.I / (2 * (E : ℂ)) * Complex.exp (-Complex.I * (E : ℂ) * ((|t| : ℝ) : ℂ))
    (∀ δ : ℝ, 0 < δ → δ < E → ∀ t : ℝ,
      Integrable (integrand δ t) volume ∧
      K δ t = -Complex.I / (2 * energy δ) *
        Complex.exp (-Complex.I * energy δ * ((|t| : ℝ) : ℂ))) ∧
    (∀ t : ℝ, Tendsto (fun δ => K δ t) (𝓝[>] 0) (𝓝 (K₀ t))) ∧
    (∀ s : Set ℝ, Bornology.IsBounded s → TendstoUniformlyOn K K₀ (𝓝[>] 0) s) ∧
    (¬ TendstoUniformly K K₀ (𝓝[>] 0)) ∧
    (∀ δ : ℝ, 0 < δ → δ < E →
      (∀ z : ℂ, (z ^ 2 - energy δ ^ 2 = 0 ∧ z.im < 0) ↔ z = energy δ) ∧
      (energy δ).re = E ∧ (energy δ).im = -δ ∧
      (∀ z : ℂ, (z ^ 2 - energy δ ^ 2 = 0 ∧ 0 < z.im) ↔ z = -energy δ) ∧
      (-energy δ).re = -E ∧ (-energy δ).im = δ ∧
      (∀ t : ℝ, 0 < t →
        K δ t = -Complex.I / (2 * energy δ) *
          Complex.exp (-Complex.I * energy δ * (t : ℂ)) ∧
        K₀ t = -Complex.I / (2 * (E : ℂ)) *
          Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ))) ∧
      (∀ t : ℝ, t < 0 →
        K δ t = -Complex.I / (2 * energy δ) *
          Complex.exp (Complex.I * energy δ * (t : ℂ)) ∧
        K₀ t = -Complex.I / (2 * (E : ℂ)) *
          Complex.exp (Complex.I * (E : ℂ) * (t : ℂ))))

end WantedExt.Physics
