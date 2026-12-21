/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.PredictiveCodingAmplification
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Green-function data for the identity-weight predictive-coding recurrence

The Fourier integral and its convolution use the amplification and solution model of
`PredictiveCodingAmplification`. Finite dissipative tangencies record the hypotheses of the
source's marginal-stability theorem, not its conclusion. The accompanying WantedExt module
states the fundamental-solution, bounded-data and marginal-stability proof obligations.

Source: G. Faye, G. Fouilhé and R. VanRullen, *Mathematical Derivation of Wave Propagation
Properties in Hierarchical Neural Networks with Predictive Coding Feedback Dynamics*,
Bulletin of Mathematical Biology 85 (2023), equations (11)–(14) and Theorem 1,
https://doi.org/10.1007/s11538-023-01186-9.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Domains.Biology.Neuroscience.PredictiveCodingAmplification

/-- For real weights `a`, `b`, `l`, natural time `n` and integer layer `j`, the Fourier coefficient
`(2π)⁻¹ ∫_{-π}^π exp(i j θ) amplification(a,b,l,θ)^n dθ`. It is also defined at time zero.
The complex quotient is totalized; the source interprets it when `0 ≤ b < 1`.

Source: Faye–Fouilhé–VanRullen (2023), equation (13), with the time-zero integral introduced here
for the initial Dirac sequence specified immediately before (13). -/
def green (a b l : ℝ) (n : ℕ) (j : ℤ) : ℂ :=
  (↑((2 * Real.pi)⁻¹) : ℂ) *
    (∫ θ in -Real.pi..Real.pi,
      Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) * amplification a b l θ ^ n)

/-- For a real initial sequence `h` on integer layers, the convolution
`∑ k, Re(green(a,b,l,n,j-k)) h(k)` at natural time `n` and layer `j`. The infinite sum is
Lean's totalized sum; its convergence is a separate obligation, not part of this definition.

Source: introduced here for the real-valued convolution in Faye–Fouilhé–VanRullen (2023),
equation (14). The source's real Green function is represented by the real component. -/
def response (a b l : ℝ) (h : ℤ → ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  ∑' k : ℤ, (green a b l n (j - k)).re * h k

/-- At a real frequency `θ₀`, there are a real drift `c`, a complex diffusion coefficient `σ`
with positive real part, and a positive integer `μ`, such that near zero
`amplification(θ₀+θ)/amplification(θ₀) = exp(-i c θ - σ θ^(2μ) + r(θ))`,
where `r(θ) = O(θ^(2μ+1))`. The denominator's unit modulus is a separate hypothesis.

Source: Faye–Fouilhé–VanRullen (2023), Theorem 1, the local expansion at each tangency. -/
def HasDissipativeTangency (a b l θ₀ : ℝ) : Prop :=
  ∃ (c : ℝ) (σ : ℂ) (μ : ℕ), 0 < μ ∧ 0 < σ.re ∧
    ∃ r : ℝ → ℂ,
      Asymptotics.IsBigO (𝓝 0) r (fun θ : ℝ => (θ : ℂ) ^ (2 * μ + 1)) ∧
      ∀ᶠ θ in 𝓝 0,
        amplification a b l (θ₀ + θ) / amplification a b l θ₀ =
          Complex.exp (-(c : ℂ) * (θ : ℂ) * Complex.I -
            σ * (θ : ℂ) ^ (2 * μ) + r θ)

/-- There is a finite set of frequencies in `[-π,π]` with amplification modulus one; all other
frequencies in that interval have modulus strictly below one. At each member the local
expansion has a diffusion coefficient with positive real part and a positive integer even order
as recorded by `HasDissipativeTangency`. The real weights are `a`, `b`, `l`.
The two endpoint representatives are allowed in the finite set.

Source: Faye–Fouilhé–VanRullen (2023), Theorem 1. This records its hypotheses, not a stability
bound, and imposes no particular number or location of tangent frequencies. -/
def HasFiniteDissipativeTangencies (a b l : ℝ) : Prop :=
  ∃ K : Finset ℝ,
    (∀ θ ∈ K, θ ∈ Set.Icc (-Real.pi) Real.pi ∧ ‖amplification a b l θ‖ = 1) ∧
    (∀ θ ∈ Set.Icc (-Real.pi) Real.pi, θ ∉ K → ‖amplification a b l θ‖ < 1) ∧
    ∀ θ ∈ K, HasDissipativeTangency a b l θ

end Domains.Biology.Neuroscience.PredictiveCodingAmplification
