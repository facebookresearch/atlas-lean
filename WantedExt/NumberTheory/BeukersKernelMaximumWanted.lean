/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Order.LocalExtr

@[expose] public section

namespace WantedExt.NumberTheory.BeukersKernelMaximumWanted

open scoped Topology

noncomputable def beukersKernel (p : ℝ × ℝ) : ℝ :=
  p.1 * (1 - p.1) * p.2 * (1 - p.2) / (1 - p.1 * p.2)

/-- The two-dimensional Beukers kernel `f₂(x, y) = x(1 - x)y(1 - y)/(1 - xy)`,
with the convention `f₂(1, 1) = 0`, is continuous on `[0, 1]²` and attains its
global maximum uniquely at `(φ⁻¹, φ⁻¹)`, where `φ = (1 + √5)/2`. The maximum is
`((√5 - 1)/2)^5 = φ^(-5) = (5√5 - 11)/2`.
For every point of the square, writing `a = 1 - x ≥ 0` and `b = 1 - y ≥ 0` gives
`1 - xy = a + b - ab ≥ max(a, b)` and `0 ≤ f₂(x, y) ≤ min(a, b)`.
Both `min(a, b)` and the kernel tend to zero as `(x, y)` tends to `(1, 1)` within
the square. The real division in the definition evaluates to zero at the corner.

Source: F. Beukers, "A note on the irrationality of ζ(2) and ζ(3)", Bulletin of
the London Mathematical Society 11 (1979), no. 3, 268–272, p. 269,
https://doi.org/10.1112/blms/11.3.268. -/
public theorem_wanted beukersKernel_maximum :
    let square : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1).prod (Set.Icc (0 : ℝ) 1)
    let m : ℝ × ℝ := (Real.goldenRatio⁻¹, Real.goldenRatio⁻¹)
    beukersKernel (1, 1) = 0 ∧
    ContinuousOn beukersKernel square ∧
    m ∈ square ∧
    IsMaxOn beukersKernel square m ∧
    (∀ p ∈ square, beukersKernel p = beukersKernel m → p = m) ∧
    beukersKernel m = ((Real.sqrt 5 - 1) / 2) ^ 5 ∧
    ((Real.sqrt 5 - 1) / 2) ^ 5 = Real.goldenRatio ^ (-5 : ℤ) ∧
    Real.goldenRatio ^ (-5 : ℤ) = (5 * Real.sqrt 5 - 11) / 2 ∧
    (∀ p ∈ square,
      let a := 1 - p.1
      let b := 1 - p.2
      0 ≤ a ∧ 0 ≤ b ∧
      1 - p.1 * p.2 = a + b - a * b ∧
      max a b ≤ 1 - p.1 * p.2 ∧
      0 ≤ beukersKernel p ∧ beukersKernel p ≤ min a b) ∧
    Filter.Tendsto (fun p : ℝ × ℝ => min (1 - p.1) (1 - p.2))
      (𝓝[square] (1, 1)) (𝓝 0) ∧
    Filter.Tendsto beukersKernel (𝓝[square] (1, 1)) (𝓝 0)

end WantedExt.NumberTheory.BeukersKernelMaximumWanted
