/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Diffusive shock acceleration power law -/

open Filter Topology

namespace WantedExt.Physics.MHD

open Real

/-- **Diffusive shock acceleration (Krymsky; Axford–Leer–Skadron; Bell; Blandford–Ostriker).**
A steady planar shock at `x = 0` has upstream speed `u₁ > 0` (`x < 0`) and downstream speed
`u₂ = u₁/r` (`x > 0`), compression ratio `r > 1`. Let the diffusion coefficient `κ(x, p) > 0` be
bounded and `C¹` in `x` on each side, let the seed spectrum `f∞ ≥ 0` be bounded and continuous on
`p ≥ 0`, and let the phase-space density `f(x, p)` be bounded, continuous, `C²` in `x` for
`x ≠ 0` and differentiable in `p` at `x = 0`, solving the steady diffusion–convection equation
`u ∂ₓf = ∂ₓ(κ∂ₓf) + ⅓(du/dx) p ∂ₚf`, that is:

* `uᵢ ∂ₓf = ∂ₓ(κ ∂ₓf)` on each side;
* at the shock, `[κ∂ₓf]₀₋^₀₊ = ⅓(u₁ - u₂) p ∂ₚf(0, p)` (one-sided limits);
* `f(x, p) → f∞(p)` as `x → -∞`.

Then downstream `f(x, p) = q p^(-q) ∫₀^p p'^(q-1) f∞(p') dp'` with `q = 3r/(r-1)`, independent
of `κ`; if `f∞ = 0` above `p₀` then `f ∝ p^(-q)` for `p > p₀`; and for a strong shock `r = 4`
the index is `q = 4`, so above the injection momenta `4πp² f ∝ p⁻²` (an `E⁻²` spectrum for
relativistic particles).

Sources: G. F. Krymsky, Doklady Akademii Nauk SSSR 234 (1977), 1306; W. I. Axford, E. Leer and
G. Skadron, Proceedings of the 15th International Cosmic Ray Conference (Plovdiv) 11 (1977),
132; A. R. Bell, "The acceleration of cosmic rays in shock fronts – I", Monthly Notices of the
Royal Astronomical Society 182 (1978), 147–156, doi:10.1093/mnras/182.2.147; R. D. Blandford and
J. P. Ostriker, "Particle acceleration by astrophysical shocks", The Astrophysical Journal 221
(1978), L29–L32; L. O'C. Drury, "An introduction to the theory of diffusive shock acceleration of
energetic particles in tenuous plasmas", Reports on Progress in Physics 46 (1983), 973–1027,
doi:10.1088/0034-4885/46/8/002. -/
public theorem_wanted diffusive_shock_acceleration (u₁ r : ℝ) (hu₁ : 0 < u₁) (hr : 1 < r)
    (κ f : ℝ → ℝ → ℝ) (finf : ℝ → ℝ)
    (hκ : ∀ x p, 0 < κ x p) (hκb : ∃ K : ℝ, ∀ x p, κ x p ≤ K)
    (hκC : ∀ p, ContDiffOn ℝ 1 (fun x => κ x p) {x | x ≠ 0})
    (hfinf : ContinuousOn finf (Set.Ici 0)) (hfinf0 : ∀ p, 0 ≤ finf p)
    (hfinfb : ∃ C : ℝ, ∀ p, |finf p| ≤ C)
    (hfb : ∃ C : ℝ, ∀ x p, 0 < p → |f x p| ≤ C) (hfc : ∀ p, Continuous (fun x => f x p))
    (hfC : ∀ p, 0 < p → ContDiffOn ℝ 2 (fun x => f x p) {x | x ≠ 0})
    (hfp : ∀ p, 0 < p → DifferentiableAt ℝ (fun p' => f 0 p') p)
    (hup : ∀ p, 0 < p → ∀ x, x < 0 →
      u₁ * deriv (fun y => f y p) x = deriv (fun y => κ y p * deriv (fun z => f z p) y) x)
    (hdown : ∀ p, 0 < p → ∀ x, 0 < x →
      u₁ / r * deriv (fun y => f y p) x = deriv (fun y => κ y p * deriv (fun z => f z p) y) x)
    (hjump : ∀ p, 0 < p → ∃ Fm Fp : ℝ,
      Tendsto (fun x => κ x p * deriv (fun z => f z p) x) (𝓝[<] 0) (𝓝 Fm) ∧
      Tendsto (fun x => κ x p * deriv (fun z => f z p) x) (𝓝[>] 0) (𝓝 Fp) ∧
      Fp - Fm = (1 / 3) * (u₁ - u₁ / r) * p * deriv (fun p' => f 0 p') p)
    (hfar : ∀ p, 0 < p → Tendsto (fun x => f x p) atBot (𝓝 (finf p))) :
    let q : ℝ := 3 * r / (r - 1)
    q = 3 * u₁ / (u₁ - u₁ / r) ∧
    (∀ x p, 0 < x → 0 < p →
      f x p = q * p ^ (-q) * ∫ p' in (0 : ℝ)..p, p' ^ (q - 1) * finf p') ∧
    (∀ p₀, 0 < p₀ → (∀ p, p₀ < p → finf p = 0) →
      ∃ A : ℝ, ∀ x p, 0 < x → p₀ < p → f x p = A * p ^ (-q)) ∧
    (r = 4 → q = 4 ∧ ∀ p₀, 0 < p₀ → (∀ p, p₀ < p → finf p = 0) →
      ∃ A : ℝ, ∀ x p, 0 < x → p₀ < p → 4 * π * p ^ 2 * f x p = A * p ^ (-2 : ℝ))

end WantedExt.Physics.MHD
