/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MorphogenGradient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Basic

@[expose] public section

/-!
# Self-enhanced nonlinear morphogen degradation and amplitude robustness

With self-enhanced power-law degradation, the steady-state morphogen gradient is an exact
decaying power law whose French-flag threshold position stays bounded as the source flux
tends to infinity.
-/

open Real Set Filter Topology
open scoped ContDiff

namespace WantedExt.Biology.SelfEnhancedDegradation

/-- The power-law exponent `p = 2 / (n - 1)` for cooperativity `n > 1`. -/
noncomputable def powerExponent (n : ℝ) : ℝ :=
  2 / (n - 1)

/-- The power-law amplitude `A = (p (p + 1) D / k) ^ (1 / (n - 1))`. -/
noncomputable def powerAmplitude (D k n : ℝ) : ℝ :=
  (powerExponent n * (powerExponent n + 1) * D / k) ^ (1 / (n - 1))

/-- The shift `x₀(j) = (p D A / j) ^ (1 / (p + 1))` fixing the source flux `j`. -/
noncomputable def powerShift (D k n j : ℝ) : ℝ :=
  (powerExponent n * D * powerAmplitude D k n / j) ^ (1 / (powerExponent n + 1))

/-- The power-law steady-state profile `c(x) = A (x + x₀) ^ (-p)`. -/
noncomputable def powerProfile (D k n j x : ℝ) : ℝ :=
  powerAmplitude D k n * (x + powerShift D k n j) ^ (-powerExponent n)

/-- The nonlinear French-flag boundary `x_θ = (A / θ) ^ (1 / p) - x₀`. -/
noncomputable def powerThresholdPosition (D k n j θ : ℝ) : ℝ :=
  (powerAmplitude D k n / θ) ^ (1 / powerExponent n) - powerShift D k n j

/-- For diffusivity `D > 0`, degradation coefficient `k > 0`, cooperativity `n > 1`, source fluxes
`0 < j₀ < j₀'` and a threshold `0 < θ < c(0)`, where `c` is the power-law profile at flux `j₀`,
self-enhanced nonlinear morphogen degradation yields an exact power-law steady state whose
French-flag threshold stays bounded under arbitrarily large source flux, in contrast to the
unbounded logarithmic drift of linear gradients. See A. Eldar, D. Rosin, B.-Z. Shilo and N. Barkai,
"Self-Enhanced Ligand Degradation Underlies Robustness of Morphogen Gradients", Developmental Cell
5(4) (2003), 635–646, Theoretical Analysis. -/
theorem_wanted selfEnhancedDegradation_robustness (D k n j₀ j₀' θ : ℝ)
    (hD : 0 < D) (hk : 0 < k) (hn : 1 < n) (hj₀ : 0 < j₀) (hj : j₀ < j₀')
    (hθ : 0 < θ) (hθc : θ < powerProfile D k n j₀ 0) :
    0 < powerExponent n ∧
    0 < powerAmplitude D k n ∧
    (∀ j, 0 < j → 0 < powerShift D k n j) ∧
    (∀ j, 0 < j →
      (∀ x, 0 ≤ x → 0 < powerProfile D k n j x) ∧
      StrictAntiOn (powerProfile D k n j) (Ici 0) ∧
      ContDiffOn ℝ ∞ (powerProfile D k n j) (Ici 0) ∧
      (∀ x, 0 < x → D * deriv (deriv (powerProfile D k n j)) x
        = k * (powerProfile D k n j x) ^ n) ∧
      -D * deriv (powerProfile D k n j) 0 = j ∧
      Tendsto (powerProfile D k n j) atTop (nhds 0)) ∧
    0 < powerThresholdPosition D k n j₀ θ ∧
    powerProfile D k n j₀ (powerThresholdPosition D k n j₀ θ) = θ ∧
    0 < powerThresholdPosition D k n j₀' θ ∧
    powerProfile D k n j₀' (powerThresholdPosition D k n j₀' θ) = θ ∧
    0 < powerThresholdPosition D k n j₀' θ - powerThresholdPosition D k n j₀ θ ∧
    powerThresholdPosition D k n j₀' θ - powerThresholdPosition D k n j₀ θ
      = powerShift D k n j₀ - powerShift D k n j₀' ∧
    powerThresholdPosition D k n j₀' θ - powerThresholdPosition D k n j₀ θ
      < powerShift D k n j₀ ∧
    Tendsto (fun j => powerThresholdPosition D k n j θ) atTop
      (nhds ((powerAmplitude D k n / θ) ^ (1 / powerExponent n))) ∧
    MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j₀' θ
        - MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j₀ θ
      = MathlibExt.Biology.Dynamics.MorphogenGradient.decayLength D k * log (j₀' / j₀) ∧
    Tendsto (fun j =>
        MathlibExt.Biology.Dynamics.MorphogenGradient.thresholdPosition D k j θ)
      atTop atTop

end WantedExt.Biology.SelfEnhancedDegradation
