/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.BernoulliStreamline
public import Mathlib.Analysis.Real.Sqrt

namespace WantedExt.Physics

/-- Ideal incompressible Pitot-static speed. A steady inviscid flow of constant density
`ρ > 0` satisfies the streamline hypotheses of `EarthScience.bernoulli_along_streamline`.
At the reference parameter `a`, the speed is `V ≥ 0` and the static pressure is `p`.
Along a sequence of parameters on the same streamline, the speed tends to zero, the
pressure tends to the stagnation reading `p₀`, and the potential tends to its value at `a`.
Both readings use the single pressure field `P`, hence the same pressure reference.

Then `p₀ - p = ρ * V ^ 2 / 2` and `V = Real.sqrt (2 * (p₀ - p) / ρ)`.
The pressure difference is nonnegative, `V` is the unique nonnegative speed satisfying
the pressure identity, and `V = 0` exactly when `p₀ = p`. The limits explicitly represent
the stagnation state, which need not be attained inside the open parameter set.

Source: MIT OpenCourseWare, *Unified Engineering*, Fluids Lab 1 lecture notes (2005),
“Bernoulli Equation”, “Pitot-Static Tube”, and “Airspeed Measurement”:
https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/122da0ffdc4a15d958685358dde118f3_sp7_notes.pdf -/
public theorem_wanted ideal_incompressible_pitot_static_speed
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (P Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ρ V p p₀ : ℝ)
    (hρ : 0 < ρ) (hV : 0 ≤ V)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ)
    (hs : IsOpen s) (hs' : IsPreconnected s)
    (hγ : IsIntegralCurveOn γ (fun _ => u) s)
    (hu : ∀ t ∈ s, DifferentiableAt ℝ u (γ t))
    (hP : ∀ t ∈ s, DifferentiableAt ℝ P (γ t))
    (hΦ : ∀ t ∈ s, DifferentiableAt ℝ Φ (γ t))
    (hEuler : ∀ t ∈ s, @inner ℝ _ _ (u (γ t)) ((fderiv ℝ u (γ t)) (u (γ t))) +
      (1 / ρ) * (fderiv ℝ P (γ t)) (u (γ t)) + (fderiv ℝ Φ (γ t)) (u (γ t)) = 0)
    (a : ℝ) (ha : a ∈ s) (hstatic : P (γ a) = p) (hspeed : ‖u (γ a)‖ = V)
    (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ s)
    (hpressure : Filter.Tendsto (fun n => P (γ (τ n))) Filter.atTop (nhds p₀))
    (hrest : Filter.Tendsto (fun n => ‖u (γ (τ n))‖) Filter.atTop (nhds 0))
    (hpotential : Filter.Tendsto (fun n => Φ (γ (τ n))) Filter.atTop (nhds (Φ (γ a)))) :
    p₀ - p = ρ * V ^ 2 / 2 ∧
    V = Real.sqrt (2 * (p₀ - p) / ρ) ∧
    0 ≤ p₀ - p ∧
    (∀ W : ℝ, (0 ≤ W ∧ p₀ - p = ρ * W ^ 2 / 2) ↔ W = V) ∧
    (V = 0 ↔ p₀ = p)

end WantedExt.Physics
