/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Physlib.SpaceAndTime.Space.Derivatives.Curl

/-! # Exponential magnetic screening in the London model -/

namespace WantedExt.Physics

/-- In the London model, let `μ₀, n, m > 0`, `q ≠ 0`, and let the penetration depth be
`λ = √(m / (μ₀ n q²))`. A real profile `b`, continuous and bounded on `[0, ∞)` and twice
continuously differentiable on `(0, ∞)`, has surface value `b 0 = B₀`, for arbitrary real `B₀`.
On the open half-space `p 0 > 0`, let `B p = (0, 0, b (p 0))`, and let `J` be a continuously
differentiable spatial current field. If Ampère's law without displacement current gives
`curl B = μ₀ • J` and the London model assumption gives `curl J = -(n q² / m) • B`, then
`b x = B₀ exp (-x / λ)` for every `x ≥ 0`, and
`J p = (0, B₀ / (μ₀ λ) exp (-(p 0) / λ), 0)` whenever `p 0 > 0`.

The functions are extended to all real or spatial arguments, with hypotheses imposed only on
the stated domains. No differentiability or current formula is required at the surface.
London's equation is a hypothesis of the model; boundedness excludes the growing exponential.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
New Millennium Edition, online edition, California Institute of Technology, Sections 21-5 and 21-6:
https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S6. -/
public theorem_wanted exponential_magnetic_screening
    (μ₀ n m q B₀ lambda : ℝ) (hμ₀ : 0 < μ₀) (hn : 0 < n) (hm : 0 < m) (hq : q ≠ 0)
    (hLambda : lambda = Real.sqrt (m / (μ₀ * n * q ^ 2)))
    (b : ℝ → ℝ) (hb_continuous : ContinuousOn b (Set.Ici 0))
    (hb_smooth : ContDiffOn ℝ 2 b (Set.Ioi 0))
    (hb_bounded : Bornology.IsBounded (b '' Set.Ici 0)) (hb_surface : b 0 = B₀)
    (B J : Space → EuclideanSpace ℝ (Fin 3))
    (hB : ∀ p : Space, 0 < p 0 → B p = WithLp.toLp 2 ![0, 0, b (p 0)])
    (hJ_smooth : ContDiffOn ℝ 1 J {p : Space | 0 < p 0})
    (hAmpere : ∀ p : Space, 0 < p 0 → Space.curl B p = μ₀ • J p)
    (hLondon : ∀ p : Space, 0 < p 0 →
      Space.curl J p = -(n * q ^ 2 / m) • B p) :
    (∀ x : ℝ, 0 ≤ x → b x = B₀ * Real.exp (-x / lambda)) ∧
      ∀ p : Space, 0 < p 0 →
        J p = WithLp.toLp 2 ![0, B₀ / (μ₀ * lambda) * Real.exp (-(p 0) / lambda), 0]

end WantedExt.Physics
