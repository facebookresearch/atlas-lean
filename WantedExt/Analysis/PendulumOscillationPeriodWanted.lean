/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Bounds.Basic

/-- Oscillation period of a frictionless pendulum released from rest.

Given length `L > 0`, gravitational acceleration `g > 0`, and release angle
`a ∈ (0, π)`, let `γ : ℝ → ℝ × ℝ` be an integral curve on all of `ℝ` of the
pendulum field `f q = (q.2, -(g / L) * sin q.1)` with `γ 0 = (a, 0)`, i.e. the
phase-plane motion satisfying `θ'' = -(g / L) * sin θ` with
`(θ 0, θ' 0) = (a, 0)`. The oscillation period is the least `T > 0` with
`γ T = (a, 0)`: `IsLeast {t | 0 < t ∧ γ t = (a, 0)} T`.

Source: Jiří Lebl, *Notes on Diffy Qs*, ed. 6, v6.11, §8.3.1, p. 364 (equation
and phase coordinates) and p. 366 (release condition and period).
-/
public def_wanted pendulumOscillationPeriod (L g a : ℝ) (hL : 0 < L) (hg : 0 < g)
    (ha : a ∈ Set.Ioo 0 Real.pi) (γ : ℝ → ℝ × ℝ)
    (hint : IsIntegralCurve γ (fun _ => fun q : ℝ × ℝ => (q.2, -(g / L) * Real.sin q.1)))
    (h0 : γ 0 = (a, 0)) :
    { T : ℝ // IsLeast { t | 0 < t ∧ γ t = (a, 0) } T }
