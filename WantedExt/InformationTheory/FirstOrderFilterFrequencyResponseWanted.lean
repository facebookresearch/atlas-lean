/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.ControlTheory.Signals.FirstOrderFilters

/-!
# Frequency response of first-order low-pass and high-pass filters
-/

public section

open Filter
open scoped Topology

namespace InformationTheory

/-- Frequency response of the first-order low-pass filter `1 / (1 + sτ)` and its
complementary high-pass filter `sτ / (1 + sτ)`, for a positive real time constant `τ`, given by
`firstOrderLowPass (ω * τ)` and `firstOrderHighPass (ω * τ)`.
Their squared gains are complementary, their phases have the stated arctangent formulas,
and each gain is `1 / √2` exactly at `|ω| = 1 / τ`, with the signed corner phases.
The decibel responses have the stated limits and logarithmic asymptotes, whose slopes
are respectively `-20` and `20` decibels per decade.

Here `atAbsInfinity` means `|ω| → ∞`. The optional `phase` assigns no phase to a zero
response. High-pass decibels near zero use a punctured neighborhood, since decibels
are physically defined only for nonzero gain.

Source: K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists
and Engineers*, 2nd ed., Princeton University Press, 2021, electronic edition v3.0i,
§9.6, Figure 9.14a and the following Bode approximations, p. 9-32, treat the low-pass system
`G(s) = a / (s + a)`, `a > 0`. Here `a = 1 / τ`; the statement also treats its complementary
high-pass response. See http://fbsbook.org. -/
theorem_wanted firstOrderFilterFrequencyResponse (τ : ℝ) (hτ : 0 < τ) :
    let H_L : ℝ → ℂ := fun ω => MathlibExt.ControlTheory.firstOrderLowPass (ω * τ)
    let H_H : ℝ → ℂ := fun ω => MathlibExt.ControlTheory.firstOrderHighPass (ω * τ)
    let phase : ℂ → Option ℝ := fun z => if z = 0 then none else some (Complex.arg z)
    let db : ℂ → ℝ := fun z => 20 * Real.logb 10 ‖z‖
    let atAbsInfinity : Filter ℝ := comap (fun ω : ℝ => |ω|) atTop
    (∀ ω : ℝ,
      H_H ω = (Complex.I * (ω : ℂ) * (τ : ℂ)) /
        (1 + Complex.I * (ω : ℂ) * (τ : ℂ)) ∧
      ‖H_L ω‖ ^ 2 = 1 / (1 + ω ^ 2 * τ ^ 2) ∧
      ‖H_H ω‖ ^ 2 = (ω ^ 2 * τ ^ 2) / (1 + ω ^ 2 * τ ^ 2) ∧
      ‖H_L ω‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖H_H ω‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖H_L ω‖ ^ 2 + ‖H_H ω‖ ^ 2 = 1 ∧
      Complex.arg (H_L ω) = -Real.arctan (ω * τ) ∧
      Complex.arg (H_L ω) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      phase (H_L ω) = some (-Real.arctan (ω * τ)) ∧
      (ω ≠ 0 → Complex.arg (H_H ω) = Real.arctan (1 / (ω * τ)) ∧
        phase (H_H ω) = some (Real.arctan (1 / (ω * τ)))) ∧
      (0 < ω → 0 < Complex.arg (H_H ω)) ∧
      (ω < 0 → Complex.arg (H_H ω) < 0) ∧
      (‖H_L ω‖ = 1 / Real.sqrt 2 ↔ |ω| = 1 / τ) ∧
      (‖H_H ω‖ = 1 / Real.sqrt 2 ↔ |ω| = 1 / τ) ∧
      db (H_L ω) = -10 * Real.logb 10 (1 + ω ^ 2 * τ ^ 2)) ∧
    Tendsto (fun ω => ‖H_L ω‖) (𝓝 (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun ω => ‖H_H ω‖) (𝓝 (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun ω => ‖H_L ω‖) atAbsInfinity (𝓝 0) ∧
    Tendsto (fun ω => ‖H_H ω‖) atAbsInfinity (𝓝 1) ∧
    H_H 0 = 0 ∧
    phase (H_H 0) = none ∧
    Complex.arg (H_L (1 / τ)) = -(Real.pi / 4) ∧
    Complex.arg (H_H (1 / τ)) = Real.pi / 4 ∧
    Complex.arg (H_L (-(1 / τ))) = Real.pi / 4 ∧
    Complex.arg (H_H (-(1 / τ))) = -(Real.pi / 4) ∧
    Tendsto (fun ω => db (H_L ω)) (𝓝 (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun ω => db (H_L ω) - (-20 * Real.logb 10 (|ω| * τ)))
      atAbsInfinity (𝓝 0) ∧
    Tendsto (fun ω => db (H_H ω) - 20 * Real.logb 10 (|ω| * τ))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun ω => db (H_H ω)) atAbsInfinity (𝓝 0)

end InformationTheory
