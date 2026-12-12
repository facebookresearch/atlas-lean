/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Refractive index of a dilute medium of bound charges -/

open Asymptotics Filter Topology
open scoped BigOperators

namespace WantedExt.Physics

/-- The dilute-medium index for fields proportional to `exp (i ω t)`, with signed charges `q`,
nonnegative densities `N`, positive masses `m`, nonnegative resonances `ω₀` and damping rates `γ`,
and positive vacuum permittivity `ε₀`. Frequencies are positive and avoid undamped resonances.
This statement uses a finite family of species; no convergence claim for an infinite mixture
is made. The formula defines the first-order model, whose physical use requires `|n - 1| ≪ 1`;
this qualitative validity condition is not replaced by a numerical cutoff.

Writing `n = n' - i n''`, absorption is `n'' = -im n ≥ 0`. The plane wave
`exp (i ω (t - n z / c))` has the stated real phase and relative intensity attenuation factor
`exp (-2 ω n'' z / c)`. For `c > 0` and `n' ≠ 0`, its unique constant-phase velocity is `c / n'`.
Relative intensity means squared complex amplitude, normalized to the unit incident wave.
Undamped active species below every resonance give `n' > 1` and a positive frequency derivative.

For free charges, `ωpSq` is the squared plasma frequency and `n = 1 - ωpSq / (2 ω²)`.
Squaring this formula retains a quadratic correction. Scaling every density by a real parameter
`δ` gives squared-index error `O(δ²)` as `δ → 0`, expressing the first-order approximation.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition, Basic Books, 2010, Section 30-7 and Sections 31-1 to 31-5;
California Institute of Technology online edition:
https://www.feynmanlectures.caltech.edu/I_30.html and
https://www.feynmanlectures.caltech.edu/I_31.html. -/
public theorem_wanted refractive_index_dilute_medium {ι : Type*} [Fintype ι]
    (N q m ω₀ γ : ι → ℝ) (ε₀ ω : ℝ)
    (hN : ∀ j, 0 ≤ N j) (hm : ∀ j, 0 < m j)
    (hω₀ : ∀ j, 0 ≤ ω₀ j) (hγ : ∀ j, 0 ≤ γ j)
    (hε₀ : 0 < ε₀) (hω : 0 < ω)
    (hAway : ∀ j, γ j = 0 → ω ≠ ω₀ j) :
    let A : ι → ℝ := fun j => N j * q j ^ 2 / (2 * ε₀ * m j)
    let n : ℝ → ℂ := fun ν => 1 + ∑ j,
      (A j : ℂ) / (((ω₀ j ^ 2 - ν ^ 2 : ℝ) : ℂ) + Complex.I * (γ j * ν : ℝ))
    let nReal : ℝ := (n ω).re
    let nAbs : ℝ := -(n ω).im
    let wave : ℝ → ℝ → ℝ → ℂ := fun c t z =>
      Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - n ω * (z : ℂ) / (c : ℂ)))
    let phase : ℝ → ℝ → ℝ → ℝ := fun c t z => ω * (t - nReal * z / c)
    let ωpSq : ℝ := ∑ j, N j * q j ^ 2 / (ε₀ * m j)
    n ω = (nReal : ℂ) - Complex.I * (nAbs : ℂ) ∧
    nAbs = ∑ j, A j * (γ j * ω) /
      ((ω₀ j ^ 2 - ω ^ 2) ^ 2 + γ j ^ 2 * ω ^ 2) ∧
    0 ≤ nAbs ∧
    (∀ c : ℝ, 0 < c →
      (∀ t z : ℝ,
        wave c t z = (Real.exp (-ω * nAbs * z / c) : ℂ) *
          Complex.exp (Complex.I * (phase c t z : ℂ)) ∧
        Complex.normSq (wave c t z) = Real.exp (-2 * ω * nAbs * z / c)) ∧
      (∀ t z : ℝ, 0 ≤ z → Complex.normSq (wave c t z) ≤ 1) ∧
      (nReal ≠ 0 → ∀ v : ℝ,
        (∀ t z s : ℝ, phase c (t + s) (z + v * s) = phase c t z) ↔ v = c / nReal)) ∧
    ((∀ j, γ j = 0) → (∀ j, ω < ω₀ j) → (∃ j, N j * q j ≠ 0) →
      1 < nReal ∧ 0 < deriv (fun ν : ℝ => (n ν).re) ω) ∧
    ((∀ j, ω₀ j = 0 ∧ γ j = 0) →
      n ω = ((1 - ωpSq / (2 * ω ^ 2) : ℝ) : ℂ) ∧
      (n ω) ^ 2 = ((1 - ωpSq / ω ^ 2 + (ωpSq / (2 * ω ^ 2)) ^ 2 : ℝ) : ℂ) ∧
      (fun δ : ℝ => (1 + (δ : ℂ) * (n ω - 1)) ^ 2 -
        ((1 - δ * ωpSq / ω ^ 2 : ℝ) : ℂ)) =O[𝓝 0] fun δ : ℝ => δ ^ 2)

end WantedExt.Physics
