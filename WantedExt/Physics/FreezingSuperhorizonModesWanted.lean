/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Filter
open scoped Topology

namespace WantedExt.Physics

/-- **Freezing of superhorizon modes in de Sitter space.** Let `H > 0`, `k > 0`, and
`a τ = -1 / (H * τ)` for `τ < 0`. Use cosmic time `τ(t) = -exp (-H * t) / H`, so
`a (τ(t)) = exp (H * t)`, and write `u = a * φ`. Classical conformal-time solutions are
complex-valued functions twice continuously differentiable on `(-∞, 0)`. Then:

1. For every such `φ`, the cosmic-time equation
   `φ̈ + 3 * H * φ̇ + (k ^ 2 / a ^ 2) * φ = 0` is equivalent to
   `u'' + (k ^ 2 - 2 / τ ^ 2) * u = 0` on `τ < 0`.
2. Every classical solution is
   `A * exp (-i * k * τ) * (1 - i / (k * τ)) +
    B * exp (i * k * τ) * (1 + i / (k * τ))`, with unique complex coefficients `A, B`;
   conversely, these expressions are classical solutions.
3. There is exactly one solution on `(-∞, 0)` satisfying
   `u * (conj u)' - conj u * u' = i` and whose ratio to
   `exp (-i * k * τ) / sqrt (2 * k)` tends to `1` as `τ → -∞`:
   the Bunch–Davies mode with `A = 1 / sqrt (2 * k)` and `B = 0`.
4. For this mode, `‖φ τ‖ ^ 2 = H ^ 2 / (2 * k ^ 3) * (1 + k ^ 2 * τ ^ 2)`.
   As `τ → 0⁻`, this tends to `H ^ 2 / (2 * k ^ 3)`, and
   `k ^ 3 * ‖φ τ‖ ^ 2 / (2 * π ^ 2)` tends to `(H / (2 * π)) ^ 2`, independent of `k`.
   The superhorizon limit means `k / (a * H) = -k * τ → 0` through positive values.

All function equalities and uniqueness assertions concern `τ < 0` only; arbitrary values
outside this domain are irrelevant. Derivatives are with respect to the real time argument.

Sources: D. Baumann, *TASI Lectures on Inflation*,
https://arxiv.org/abs/0907.5424v2, §12.2, Eqs. (189), (192)–(200);
T. S. Bunch and P. C. W. Davies, *Quantum field theory in de Sitter space: renormalization
by point-splitting*, Proc. R. Soc. A 360 (1978), 117–134,
https://doi.org/10.1098/rspa.1978.0060;
L. Susskind, *The Theoretical Minimum*, Cosmology (Winter 2013), lecture 10,
https://theoreticalminimum.com/courses/cosmology/2013/winter/lecture-10. -/
public theorem_wanted freezing_superhorizon_modes (H k : ℝ) (hH : 0 < H) (hk : 0 < k) :
    let a : ℝ → ℝ := fun τ => -1 / (H * τ)
    let τOf : ℝ → ℝ := fun t => -Real.exp (-H * t) / H
    let mode : ℂ → ℂ → ℝ → ℂ := fun A B τ =>
      A * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) *
          (1 - Complex.I / ((k : ℂ) * (τ : ℂ))) +
        B * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) *
          (1 + Complex.I / ((k : ℂ) * (τ : ℂ)))
    let Sol : (ℝ → ℂ) → Prop := fun u =>
      ContDiffOn ℝ 2 u (Iio 0) ∧
        ∀ τ ∈ Iio 0, deriv (deriv u) τ + ((k ^ 2 - 2 / τ ^ 2 : ℝ) : ℂ) * u τ = 0
    let BD : (ℝ → ℂ) → Prop := fun u =>
      Sol u ∧
        (∀ τ ∈ Iio 0,
          u τ * deriv (fun s => star (u s)) τ - star (u τ) * deriv u τ = Complex.I) ∧
        Tendsto (fun τ => u τ /
          (Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) / (Real.sqrt (2 * k) : ℂ)))
          atBot (𝓝 (1 : ℂ))
    let uBD : ℝ → ℂ := mode (1 / (Real.sqrt (2 * k) : ℂ)) 0
    let φBD : ℝ → ℂ := fun τ => uBD τ / (a τ : ℂ)
    let power : ℝ → ℝ := fun τ => k ^ 3 * ‖φBD τ‖ ^ 2 / (2 * Real.pi ^ 2)
    (∀ t : ℝ, τOf t < 0 ∧ a (τOf t) = Real.exp (H * t)) ∧
    (∀ φ : ℝ → ℂ, ContDiffOn ℝ 2 φ (Iio 0) →
      let φCosmic : ℝ → ℂ := fun t => φ (τOf t)
      ((∀ t : ℝ, deriv (deriv φCosmic) t + ((3 * H : ℝ) : ℂ) * deriv φCosmic t +
          ((k ^ 2 / Real.exp (H * t) ^ 2 : ℝ) : ℂ) * φCosmic t = 0) ↔
        Sol (fun τ => (a τ : ℂ) * φ τ))) ∧
    (∀ u : ℝ → ℂ,
      Sol u ↔ ∃! p : ℂ × ℂ, EqOn u (mode p.1 p.2) (Iio 0)) ∧
    (BD uBD ∧ (∀ u : ℝ → ℂ, BD u → EqOn u uBD (Iio 0)) ∧
      ∀ A B : ℂ, EqOn uBD (mode A B) (Iio 0) →
        A = 1 / (Real.sqrt (2 * k) : ℂ) ∧ B = 0) ∧
    (∀ τ ∈ Iio 0, ‖φBD τ‖ ^ 2 = H ^ 2 / (2 * k ^ 3) * (1 + k ^ 2 * τ ^ 2)) ∧
    Tendsto (fun τ => ‖φBD τ‖ ^ 2) (𝓝[Iio 0] (0 : ℝ)) (𝓝 (H ^ 2 / (2 * k ^ 3))) ∧
    Tendsto power (𝓝[Iio 0] (0 : ℝ)) (𝓝 ((H / (2 * Real.pi)) ^ 2)) ∧
    (∀ τ ∈ Iio 0, 0 < k / (a τ * H) ∧ k / (a τ * H) = -k * τ) ∧
    Tendsto (fun τ => k / (a τ * H)) (𝓝[Iio 0] (0 : ℝ)) (𝓝 (0 : ℝ))

end WantedExt.Physics
