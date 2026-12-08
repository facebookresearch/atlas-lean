/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Total-variation error bound for describing function approximations

Fourier tail bound for a periodic signal of bounded variation: the mean-square
error of the truncation to the first `m` harmonics is at most `V² / (π ω₀ m)`,
where `V` bounds the total variation over one period. The `m = 1` case bounds
the describing-function (first-harmonic) approximation error.
-/

@[expose] public section

namespace WantedExt.Biology.DescribingFunctionErrorWanted

open scoped BigOperators ENNReal NNReal

/-- Truncation of the Fourier series of `f : ℝ → ℂ` at frequency `ω₀ > 0` to the
first `m` harmonics: `fₘ(t) = ∑_{|n| ≤ m} Cₙ e^{inω₀t}`, where
`Cₙ = (1/T) ∫_{-T/2}^{T/2} f(t) e^{-inω₀t} dt` is the `n`-th Fourier coefficient of `f` on
`[-T/2, T/2]`, with period `T = 2π / ω₀`. For `m = 1` this is the first-harmonic
(describing-function) approximation. -/
noncomputable def partialFourierSum (f : ℝ → ℂ) (ω₀ : ℝ) (hω : 0 < ω₀) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
    fourierCoeffOn (a := -(Real.pi / ω₀)) (b := Real.pi / ω₀)
        (by have := div_pos Real.pi_pos hω; linarith) f n *
      Complex.exp (Complex.I * (n : ℂ) * (ω₀ : ℂ) * (t : ℂ))

/-- Mean-square error `εₘ² = ‖f - fₘ‖₂²` of the `m`-harmonic truncation over one
period `T = 2π / ω₀`, for `ω₀ > 0`: the integral of the squared pointwise error
`|f(t) - fₘ(t)|²` over `[-T/2, T/2]`. -/
noncomputable def meanSquareError (f : ℝ → ℝ) (ω₀ : ℝ) (hω : 0 < ω₀) (m : ℕ) : ℝ :=
  let T : ℝ := 2 * Real.pi / ω₀
  ∫ t in (-T / 2)..(T / 2),
    ‖(f t : ℂ) - partialFourierSum (fun s => (f s : ℂ)) ω₀ hω m t‖ ^ 2

/-- Describing function `N = 2C₁ / (-jb)`: the complex gain of the first
harmonic `C₁` relative to the sinusoidal input of amplitude `b` (amplitude
ratio and phase shift of the fundamental). -/
noncomputable def describingFunction (C₁ : ℂ) (b : ℝ) : ℂ :=
  2 * C₁ / (-Complex.I * (b : ℂ))

/-- **Theorem 1 (Fourier tail bound for describing function approximations).**
Let `f : ℝ → ℝ` be periodic with frequency `ω₀ > 0` (period `T = 2π / ω₀`)
whose total variation over one period `[-T/2, T/2]` is at most `V`. Then the
mean-square error of the truncation to the first `m ≥ 1` harmonics satisfies
`εₘ² = ‖f - fₘ‖₂² ≤ V² / (π ω₀ m)`. In particular the describing-function
(first-harmonic) error obeys `ε₁² ≤ V² / (π ω₀)`.
The bound `V : ℝ≥0` is finite, so the hypothesis is the source's
bounded-variation setting, in which the Fourier integrals are genuine.

The total variation is Mathlib's `eVariationOn` over `[-T/2, T/2]`, the supremum over finite
partitions of the sums of `|f(x_{k+1}) - f(x_k)|`.

Sources: C. R. Giardina and P. M. Chirlian, "Bounds on the truncation error of periodic
signals", IEEE Transactions on Circuit Theory 19(2) (1972), 206–207, the bound itself; A. Dey
and S. Sen, "Describing function-based approximations of biomolecular systems", IET Systems
Biology 12(3) (2018), https://doi.org/10.1049/iet-syb.2017.0026, PMCID PMC8687285, Section 3,
Definition 1 and Theorem 1, which quotes it. -/
public theorem_wanted fourierTail_error_bound
    (f : ℝ → ℝ) (ω₀ : ℝ) (V : ℝ≥0) (hω : 0 < ω₀)
    (hper : Function.Periodic f (2 * Real.pi / ω₀))
    (hV : eVariationOn f (Set.Icc (-(Real.pi / ω₀)) (Real.pi / ω₀)) ≤ (V : ℝ≥0∞)) :
    (∀ m : ℕ, 1 ≤ m →
      meanSquareError f ω₀ hω m ≤ (V : ℝ) ^ 2 / (Real.pi * ω₀ * (m : ℝ))) ∧
      meanSquareError f ω₀ hω 1 ≤ (V : ℝ) ^ 2 / (Real.pi * ω₀)

end WantedExt.Biology.DescribingFunctionErrorWanted
