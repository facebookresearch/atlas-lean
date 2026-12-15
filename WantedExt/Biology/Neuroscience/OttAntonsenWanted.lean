/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Ott–Antonsen invariant manifold for globally coupled phase oscillators

In the continuum Kuramoto model with coupling `K`, the density `f(ω, θ, t)` of oscillators with
natural frequency `ω` and phase `θ` obeys the continuity equation
`∂f/∂t + ∂/∂θ [v f] = 0` with velocity `v = ω + (K / (2i)) (r e^{-iθ} - r̄ e^{iθ})` and order
parameter `r = ∫∫ f e^{iθ} dθ dω` (Ott and Antonsen 2008, Eqs. (4)–(5)). With an external drive
`Λ sin(Ω t - θ)`, in the frame rotating at `Ω`, the velocity becomes
`v = (ω - Ω) + Im (F e^{-iθ})` with `F = K r + Λ` (Eq. (13)). Ott and Antonsen observe that
densities whose Fourier coefficients are the powers `α^n` of a single function `α(ω, t)`, that
is (for `|α| < 1`) the Poisson kernels

  `f = (g(ω) / (2π)) (1 - |α|²) / |1 - α e^{iθ}|²`  (Eq. (8)),

solve the continuity equation exactly when `α' = -(1/2)(F α² - F̄) - i (ω - Ω) α` (Eq. (6) in the
rotating frame), that `|α| < 1` is preserved (Eq. (9)), and that for the Lorentzian frequency
density `g_L(ω) = (Δ / π) / ((ω - ω₀)² + Δ²)` the self-consistency condition `r̄ = ∫ α g_L dω`
closes at the pole `ω₀ - iΔ` when `α(·, t)` extends boundedly and holomorphically to the lower
half-plane: then `r̄(t) = α(ω₀ - iΔ, t)` obeys the two-real-dimensional equation (14), which for
`Λ = 0`, `Ω = ω₀` is Eq. (10), `ρ' = -(1 - K/2) ρ - (K/2) ρ³` for `ρ = |r|`. The invariance of the
Lorentzian manifold is stated for the strict-real-boundary subclass `Admissible` of their invariant
manifold, whose functions have modulus `< 1` on the real axis; the manifold itself (Section III)
asks only `|α(ω, t)| ≤ 1` for real `ω` and contains their example `k e^{-iωc}` with `k = c = 1`,
of modulus `1` on the whole real axis, whose angular distribution is a singular measure rather
than a density. The angular density is Mathlib's Poisson kernel `poissonKernel` of the unit disk,
and the Lorentzian density is the Cauchy density `ProbabilityTheory.cauchyPDFReal`. The printed
closed-form solution Eq. (11) of the arXiv version is inconsistent with Eq. (10) and is not used.
Attractivity of the manifold, non-Lorentzian frequency densities and finite-`N` statements are not
claimed. The invariance theorem and `Admissible` now live in
`Domains.Biology.Neuroscience.OttAntonsenInvariant`; the general pole evaluation remains here.

Sources: E. Ott and T. M. Antonsen, "Low dimensional behavior of large systems of globally
coupled oscillators", Chaos 18 (2008) 037113, Eqs. (4)–(10), (13)–(14), Sections III and IV.b
(arXiv:0806.0004).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Probability.Distributions.Cauchy
public import Domains.Biology.Neuroscience.OttAntonsenDensity
public import Domains.Biology.Neuroscience.OttAntonsenOrder
public import Domains.Biology.Neuroscience.OttAntonsenAnsatz
public import Domains.Biology.Neuroscience.OttAntonsenInvariant

@[expose] public section

namespace WantedExt.Biology.Neuroscience.OttAntonsenWanted

open Complex Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Lorentzian evaluation** (Ott and Antonsen 2008, Section III, the closure at the pole). Let
`ω₀` be real and `Δ > 0`, and let `β` be bounded by `1` and continuous on the closed lower
half-plane and holomorphic on the open lower half-plane. Then
`∫ β(ω) g_L(ω) dω = β(ω₀ - iΔ)`, where `g_L(ω) = Δ / (π ((ω - ω₀)² + Δ²))` is the Lorentzian
(Cauchy) density `cauchyPDFReal ω₀ Δ` of location `ω₀` and scale `Δ`.

Source: Ott and Antonsen (2008), Section III. -/
theorem_wanted integral_mul_lorentzian (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1) (hβc : ContinuousOn β {w | w.im ≤ 0})
    (hβd : DifferentiableOn ℂ β {w | w.im < 0}) :
    ∫ ω : ℝ, β ω * (cauchyPDFReal ω₀ Δ ω : ℂ) = β (ω₀ - (Δ : ℝ) * I)

end WantedExt.Biology.Neuroscience.OttAntonsenWanted
