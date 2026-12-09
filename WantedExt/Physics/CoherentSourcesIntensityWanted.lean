/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Intensity of equally spaced coherent sources -/

open scoped BigOperators

namespace WantedExt.Physics

open Real

open Classical in
/-- For `N ≥ 1` coherent unit-amplitude sources with successive phase step `φ`, let
`I N φ = ‖∑ k ∈ Finset.range N, Complex.exp (k * φ * Complex.I)‖ ^ 2`. Then:

1. away from `2 * π * ℤ`, `I N φ = sin (N * φ / 2) ^ 2 / sin (φ / 2) ^ 2`;
2. at an integer multiple of `2 * π`, `I N φ = N ^ 2`;
3. `I N φ = 0` exactly at `φ = 2 * π * j / N` for integers `j` not divisible by `N`;
4. the average intensity over `[0, 2 * π]` is `N`;
5. `I 2 φ = 2 + 2 * cos φ`;
6. two nonnegative amplitudes give intensity `A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * cos φ`;
7. far field: source `k` sits at `(k * d, 0)` on a line and the observation point is at
   distance `R` in direction `θ` from the normal, i.e. `R * (sin θ, cos θ)`; with
   `dist k d θ R` the Euclidean distance from source `k` to the observation point, the
   path difference `dist 0 - dist k` tends to `k * d * sin θ` as `R → ∞`, and with
   intrinsic phase `k * α` the relative phase
   `(2 * π / λ) * (dist 0 - dist k) + k * α` tends to
   `k * (2 * π * d * sin θ / λ + α)`. Here `λ > 0` is the physical convention that the
   wavelength is positive.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition (Basic Books, 2010), Sections 29-4, 29-5 and 30-1,
https://www.feynmanlectures.caltech.edu/I_29.html and
https://www.feynmanlectures.caltech.edu/I_30.html. -/
public theorem_wanted coherentSources_intensity :
    let I : ℕ → ℝ → ℝ := fun N φ =>
      ‖∑ k ∈ Finset.range N, Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)‖ ^ 2
    let dist : ℕ → ℝ → ℝ → ℝ → ℝ := fun k d θ R =>
      Real.sqrt ((R * sin θ - (k : ℝ) * d) ^ 2 + (R * cos θ) ^ 2)
    (∀ N : ℕ, 1 ≤ N →
      (∀ φ : ℝ, ¬ (∃ m : ℤ, φ = 2 * π * (m : ℝ)) →
        I N φ = sin ((N : ℝ) * φ / 2) ^ 2 / sin (φ / 2) ^ 2) ∧
      (∀ φ : ℝ, (∃ m : ℤ, φ = 2 * π * (m : ℝ)) → I N φ = (N : ℝ) ^ 2) ∧
      (∀ φ : ℝ, I N φ = 0 ↔
        ∃ j : ℤ, ¬ ((N : ℤ) ∣ j) ∧ φ = 2 * π * (j : ℝ) / (N : ℝ)) ∧
      (1 / (2 * π)) * (∫ φ in (0 : ℝ)..2 * π, I N φ) = (N : ℝ)) ∧
    (∀ φ : ℝ, I 2 φ = 2 + 2 * cos φ) ∧
    (∀ A₁ A₂ φ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
      ‖(A₁ : ℂ) + (A₂ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 =
        A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * cos φ) ∧
    (∀ k : ℕ, ∀ d θ : ℝ,
      Filter.Tendsto (fun R : ℝ => dist 0 d θ R - dist k d θ R)
        Filter.atTop (nhds ((k : ℝ) * d * sin θ))) ∧
    (∀ k : ℕ, ∀ d θ wavelength α : ℝ, 0 < wavelength →
      Filter.Tendsto
        (fun R : ℝ => (2 * π / wavelength) * (dist 0 d θ R - dist k d θ R)
          + (k : ℝ) * α)
        Filter.atTop (nhds ((k : ℝ) * (2 * π * d * sin θ / wavelength + α))))

end WantedExt.Physics
