/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Numerical dispersion of the leapfrog oscillator -/

open Asymptotics Filter Topology Set

namespace WantedExt.Physics

open Real

/-- Let `ω > 0` and `h > 0` with `ω * h < 2`, and let `x₀` and `v₀ = v_{1/2}` be real. The half-step
(leapfrog) scheme for `x'' = -ω² x` is `x (n + 1) = x n + h * v n` and
`v (n + 1) = v n - h * ω ^ 2 * x (n + 1)` for `n ≥ 0`, with `x 0 = x₀` and `v 0 = v₀`, where `v n`
is the velocity `v_{n + 1/2}`. Put `θ = 2 * arcsin (ω * h / 2)` and `ωₕ = θ / h`. Then:

* `θ ∈ (0, π)` and `cos θ = 1 - ω ^ 2 * h ^ 2 / 2`, and there are real `A` and `φ` with
  `x n = A * cos (n * θ + φ)` for all `n ≥ 0`;
* `ωₕ > ω`: the numerical solution runs ahead in phase;
* `2 * arcsin (u / 2) / u = 1 + u ^ 2 / 24 + 3 * u ^ 4 / 640 + O (u ^ 6)` as `u → 0⁺`, which is
  `ωₕ = ω * (1 + (ω h) ^ 2 / 24 + 3 * (ω h) ^ 4 / 640 + O ((ω h) ^ 6))` for `u = ω * h`;
* after `N` steps, `T = N * h`, the accumulated phase advance `N * θ` exceeds the exact one
  `ω * T` by `(ωₕ - ω) * T = ω ^ 3 * h ^ 2 * T / 24 + O (ω ^ 5 * h ^ 4 * T)`, which is strictly
  positive for `N > 0` and zero for `N = 0`; this excess is not the absolute phase of the
  trajectory, which includes the initial phase `φ`. There is an absolute constant `C`
  in `|(ωₕ - ω) * T - ω ^ 3 * h ^ 2 * T / 24| ≤ C * ω ^ 5 * h ^ 4 * T`, valid for all `ω, h, N`
  with `0 < ω`, `0 < h`, `ω * h < 2`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition, Sections 9-6 and 9-7; L. Verlet, *Computer "Experiments" on Classical
Fluids. I.*, Physical Review 159 (1967), 98–103; E. Hairer, C. Lubich and G. Wanner, *Geometric
numerical integration illustrated by the Störmer–Verlet method*, Acta Numerica 12 (2003),
399–450. -/
public theorem_wanted leapfrog_dispersion {ω h x₀ v₀ : ℝ} (hω : 0 < ω) (hh : 0 < h)
    (hωh : ω * h < 2) (x v : ℕ → ℝ) (hx0 : x 0 = x₀) (hv0 : v 0 = v₀)
    (hx : ∀ n, x (n + 1) = x n + h * v n)
    (hv : ∀ n, v (n + 1) = v n - h * ω ^ 2 * x (n + 1)) :
    let θ : ℝ := 2 * arcsin (ω * h / 2)
    (θ ∈ Ioo 0 π ∧ cos θ = 1 - ω ^ 2 * h ^ 2 / 2 ∧
      ∃ A φ : ℝ, ∀ n : ℕ, x n = A * cos (n * θ + φ)) ∧
    ω < θ / h ∧
    ((fun u : ℝ => 2 * arcsin (u / 2) / u - (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640)) =O[𝓝[>] 0]
      fun u : ℝ => u ^ 6) ∧
    ∃ C : ℝ, ∀ (ω' h' : ℝ) (N : ℕ), 0 < ω' → 0 < h' → ω' * h' < 2 →
      |(2 * arcsin (ω' * h' / 2) / h' - ω') * (N * h') - ω' ^ 3 * h' ^ 2 * (N * h') / 24| ≤
        C * ω' ^ 5 * h' ^ 4 * (N * h')

end WantedExt.Physics
