/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Total-variation error bound for describing function approximations

Fourier tail bound for a periodic signal of bounded variation: the mean-square
error of the truncation to the first `m` harmonics is at most `V² / (π ω₀ m)`,
where `V` bounds the total variation over one period. The `m = 1` case bounds
the describing-function (first-harmonic) approximation error. The page
illustrates the bound with saturation and relay nonlinearities, unimodal
signals, and Van der Pol limit-cycle analysis.
-/

@[expose] public section

namespace WantedExt.Biology.DescribingFunctionErrorWanted

open scoped BigOperators ENNReal NNReal

/-- Total variation of `f : ℝ → ℝ` over `[a, b]`: the supremum, over all finite
partitions (finite sets containing `a` and `b` with all points in `[a, b]`),
of the sum of `|f(x_{k+1}) - f(x_k)|` over consecutive partition points.
The value is `0` when `a = b`. The source also records additivity over adjacent
intervals and `V(cf) = |c| V(f)`. -/
noncomputable def totalVariation (a b : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (s : Finset ℝ) (ha : a ∈ s) (_hb : b ∈ s)
    (_hmem : ∀ x ∈ s, x ∈ Set.Icc a b),
    ∑ i : Fin (s.card - 1),
      ENNReal.ofReal |f (s.orderEmbOfFin rfl ⟨i.val, by
        have h1 := i.isLt
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega⟩) - f (s.orderEmbOfFin rfl ⟨i.val + 1, by
        have h1 := i.isLt
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega⟩)|

/-- Fourier coefficient `Cₙ = (1/T) ∫_{-T/2}^{T/2} f(t) e^{-inω₀t} dt` of
`f : ℝ → ℂ` at frequency `ω₀`, with period `T = 2π / ω₀`. -/
noncomputable def fourierCoefficient (f : ℝ → ℂ) (ω₀ : ℝ) (n : ℤ) : ℂ :=
  let T : ℝ := 2 * Real.pi / ω₀
  (T : ℂ)⁻¹ * ∫ t in (-T / 2)..(T / 2),
    f t * Complex.exp (-Complex.I * (n : ℂ) * (ω₀ : ℂ) * (t : ℂ))

/-- Truncation of the Fourier series of `f : ℝ → ℂ` at frequency `ω₀` to the
first `m` harmonics: `fₘ(t) = ∑_{|n| ≤ m} Cₙ e^{inω₀t}`. For `m = 1` this is
the first-harmonic (describing-function) approximation. -/
noncomputable def partialFourierSum (f : ℝ → ℂ) (ω₀ : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
    fourierCoefficient f ω₀ n *
      Complex.exp (Complex.I * (n : ℂ) * (ω₀ : ℂ) * (t : ℂ))

/-- Mean-square error `εₘ² = ‖f - fₘ‖₂²` of the `m`-harmonic truncation over one
period `T = 2π / ω₀`: the integral of the squared pointwise error
`|f(t) - fₘ(t)|²` over `[-T/2, T/2]`. -/
noncomputable def meanSquareError (f : ℝ → ℝ) (ω₀ : ℝ) (m : ℕ) : ℝ :=
  let T : ℝ := 2 * Real.pi / ω₀
  ∫ t in (-T / 2)..(T / 2),
    ‖(f t : ℂ) - partialFourierSum (fun s => (f s : ℂ)) ω₀ m t‖ ^ 2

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
(first-harmonic) error obeys `ε₁² ≤ V² / (π ω)`.
The bound `V : ℝ≥0` is finite, so the hypothesis is the source's
bounded-variation setting, in which the Fourier integrals are genuine.

Source: A. Dey and S. Sen, "Describing function-based approximations of
biomolecular systems" (2018), Section 3, Definition 1 and Theorem 1 (quoted
from the Fourier-series literature),
https://doi.org/10.1049/iet-syb.2017.0026, PMCID PMC8687285. -/
public theorem_wanted fourierTail_error_bound
    (f : ℝ → ℝ) (ω₀ : ℝ) (V : ℝ≥0) (hω : 0 < ω₀)
    (hper : Function.Periodic f (2 * Real.pi / ω₀))
    (hV : totalVariation (-(Real.pi / ω₀)) (Real.pi / ω₀) f ≤ (V : ℝ≥0∞)) :
    (∀ m : ℕ, 1 ≤ m →
      meanSquareError f ω₀ m ≤ (V : ℝ) ^ 2 / (Real.pi * ω₀ * (m : ℝ))) ∧
      meanSquareError f ω₀ 1 ≤ (V : ℝ) ^ 2 / (Real.pi * ω₀)

end WantedExt.Biology.DescribingFunctionErrorWanted
