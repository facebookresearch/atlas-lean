/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import PhyslibExt.EarthScience.BernoulliStreamline


/-!
# Ideal incompressible Pitot-static speed

The module `PhyslibExt.EarthScience.PitotStaticSpeed` proves
`PhyslibExt.Physics.ideal_incompressible_pitot_static_speed`.

## i. Overview

It compares the conserved Bernoulli head at a reference point with its limit
along a stagnating sequence on the same streamline. Positive constant density,
nonnegative reference speed, the open preconnected streamline and Euler hypotheses,
and the pressure, speed and equal-potential limits yield the pressure identity and
speed formula.

## ii. Key results

- `PhyslibExt.Physics.ideal_incompressible_pitot_static_speed`:
  the pressure identity, square-root formula, nonnegative pressure difference,
  uniqueness among nonnegative speeds, and the equivalence of zero speed and equal pressures.

## iii. Table of contents

- A. Pitot-static speed

## iv. References

Source: MIT OpenCourseWare, *Unified Engineering*, Fluids Lab 1 lecture notes (2005),
“Bernoulli Equation”, “Pitot-Static Tube”, and “Airspeed Measurement”:
https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/122da0ffdc4a15d958685358dde118f3_sp7_notes.pdf
-/

public section

namespace PhyslibExt.Physics

/-! ## A. Pitot-static speed -/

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
https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/122da0ffdc4a15d958685358dde118f3_sp7_notes.pdf
The pressure measurement follows MIT Fluids Lab 1; the sequential-limit form is derived. -/
public theorem ideal_incompressible_pitot_static_speed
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
    := by
  have hhead : p / ρ + V ^ 2 / 2 + Φ (γ a) = p₀ / ρ + Φ (γ a) := by
    have hlimit : Filter.Tendsto
        (fun n => P (γ (τ n)) / ρ + ‖u (γ (τ n))‖ ^ 2 / 2 + Φ (γ (τ n)))
        Filter.atTop (nhds (p₀ / ρ + Φ (γ a))) := by
      simpa using ((hpressure.div_const ρ).add ((hrest.pow 2).div_const 2)).add hpotential
    have hconst : ∀ n, P (γ (τ n)) / ρ + ‖u (γ (τ n))‖ ^ 2 / 2 + Φ (γ (τ n)) =
        p / ρ + V ^ 2 / 2 + Φ (γ a) := by
      intro n
      simpa only [hstatic, hspeed] using
        (EarthScience.bernoulli_along_streamline u P Φ ρ hρ γ hs hs' hγ hu hP hΦ
          hEuler ha (hτ n)).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => (hconst n).symm)) hlimit
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have hid : p₀ - p = ρ * V ^ 2 / 2 := by
    have h := hhead
    field_simp at h
    nlinarith
  have hratio : 2 * (p₀ - p) / ρ = V ^ 2 := by
    rw [hid]
    field_simp
  have hsqrt : V = Real.sqrt (2 * (p₀ - p) / ρ) := by
    rw [hratio, Real.sqrt_sq hV]
  refine ⟨hid, hsqrt, ?_, ?_, ?_⟩
  · rw [hid]
    exact div_nonneg (mul_nonneg hρ.le (sq_nonneg V)) zero_le_two
  · intro W
    constructor
    · rintro ⟨hW, hpressureW⟩
      have hsq : W ^ 2 = V ^ 2 := by
        nlinarith [hpressureW, hid]
      nlinarith [sq_nonneg (W - V)]
    · rintro rfl
      exact ⟨hV, hid⟩
  · constructor
    · intro hzero
      rw [hzero] at hid
      nlinarith
    · intro hequal
      simpa [hequal] using hsqrt

end PhyslibExt.Physics
