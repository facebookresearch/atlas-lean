/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ControlTheory.UnderdampedStepResponse

namespace ControlTheory.UnderdampedStep

open Filter Set
open scoped Topology

/-- **Step response and overshoot of an underdamped second-order system.** At natural
angular frequency `ω > 0` and damping ratio `0 < ζ < 1`, the unit-step equation
`x'' + 2ζω x' + ω²x = ω²` with `x(0) = x'(0) = 0` has a unique displacement and
velocity on the nonnegative half-line (including right derivatives at zero).
For `r = √(1 - ζ²)` and `b = ω r`, the displacement is
`1 - exp (-ζω t) * (cos (b t) + (ζ / r) * sin (b t))`, equivalently
`1 - (exp (-ζω t) / r) * sin (b t + arccos ζ)`. Its velocity is
`(ω / r) * exp (-ζω t) * sin (b t)`. The displacement tends to one. It attains its
maximum on the half-line at its first positive stationary point `π / b`, with overshoot
`exp (-πζ / r)`.
See Åström and Murray, *Feedback Systems*, 2nd ed., §7.3, equations (7.22)–(7.25)
and Table 7.1. -/
theorem_wanted solution_and_overshoot {ω ζ : ℝ} (hω : 0 < ω) (hζ : 0 < ζ) (hζ₁ : ζ < 1) :
    let r := Real.sqrt (1 - ζ ^ 2)
    let b := frequency ω ζ
    let a := ζ * ω
    let x := response a b
    let v := velocity a b
    IsSolution ω ζ x v ∧
      (∀ y u : ℝ → ℝ, IsSolution ω ζ y u → EqOn y x (Ici 0) ∧ EqOn u v (Ici 0)) ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t = 1 - Real.exp (-a * t) * (Real.cos (b * t) + (ζ / r) * Real.sin (b * t)) ∧
        x t = 1 - (Real.exp (-a * t) / r) * Real.sin (b * t + Real.arccos ζ) ∧
        v t = (ω / r) * Real.exp (-a * t) * Real.sin (b * t)) ∧
      Tendsto x atTop (𝓝 1) ∧
      IsLeast {t : ℝ | 0 < t ∧ v t = 0} (Real.pi / b) ∧
      (Real.pi / b) ∈ Ici (0 : ℝ) ∧ IsMaxOn x (Ici 0) (Real.pi / b) ∧
      x (Real.pi / b) - 1 = Real.exp (-(Real.pi * ζ) / r)

end ControlTheory.UnderdampedStep
