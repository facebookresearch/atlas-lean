/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import MathlibExt.Probability.LevyProcess

/-!
# Spectrally negative Lévy processes and their Laplace exponents

A Lévy process is spectrally negative when the Lévy measure of its time-one law has no mass on
`(0, ∞)` and its paths are not monotone. Its Laplace exponent is given by the Lévy–Khintchin
triple of its time-one law, and the right inverse of the exponent by a supremum of roots.

## References

* [A. Kuznetsov, A. E. Kyprianou and V. Rivero, *The theory of scale functions for spectrally
  negative Lévy processes* (§1.1)][kuznetsov2011scale]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathlibExt.Probability.SpectrallyNegativeLevy

/-- **Lévy–Khintchin triples.** `(γ, σ, ν)` is a Lévy–Khintchin triple of a measure `μ` on `ℝ`
when `σ ≥ 0`, `ν` is a measure on `ℝ` with `ν {0} = 0` and `∫ min(1, x²) dν(x) < ∞`, and the
characteristic function of `μ` is
`μ̂(t) = exp(i γ t - σ² t² / 2 + ∫ (e^{itx} - 1 - itx 𝟙_{|x| ≤ 1}) dν(x))` for every real `t`.
This is the representation of `MetaMathlibExt.levy_Khintchin`.

Source: [A. Kuznetsov, A. E. Kyprianou and V. Rivero, *The theory of scale functions for
spectrally negative Lévy processes* (§1.1, (1.1))][kuznetsov2011scale]. The source writes the
characteristic function as `e^{-Ψ}` with drift `μ` and truncation `𝟙_{|x| < 1}`; its triple
`(μ, σ, Π)` corresponds to `γ = -μ - ∫_{|x| = 1} x Π(dx)`, the same `σ²` and `ν = Π`. -/
def IsLevyKhintchinTriple (μ : Measure ℝ) (γ σ : ℝ) (ν : Measure ℝ) : Prop :=
  0 ≤ σ ∧ ν {0} = 0 ∧ (∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) ∧
    ∀ t : ℝ, charFun μ t =
      Complex.exp (Complex.I * (γ : ℂ) * (t : ℂ) - (((σ ^ 2 * t ^ 2 : ℝ) : ℂ) / 2) +
        ∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1 -
          Set.indicator {y : ℝ | |y| ≤ 1} (fun y => Complex.I * (t : ℂ) * (y : ℂ)) x) ∂ν)

/-- **Spectrally negative Lévy processes.** Let `P` be a probability measure and `F` a complete,
right-continuous filtration. A process `X` is a spectrally negative Lévy process when it belongs to
`levyProcess P F hcomplete hright`, the law of `X 1` has a Lévy–Khintchin triple `(γ, σ, ν)`
(`IsLevyKhintchinTriple`) with `ν (0, ∞) = 0`, and its paths are not monotone: they are neither
almost surely nondecreasing nor almost surely nonincreasing. This excludes a decreasing
subordinator and a pure increasing linear drift.

Source: [A. Kuznetsov, A. E. Kyprianou and V. Rivero, *The theory of scale functions for
spectrally negative Lévy processes* (§1.1)][kuznetsov2011scale]. The source excludes "the case
of monotone paths"; reading it as almost-sure monotonicity in either direction is chosen here. -/
def IsSpectrallyNegative {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (hcomplete : F.IsComplete P)
    (hright : F.IsRightContinuous) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  X ∈ levyProcess P F hcomplete hright ∧
    (∃ (γ σ : ℝ) (ν : Measure ℝ), IsLevyKhintchinTriple (P.map (X 1)) γ σ ν ∧
      ν (Set.Ioi 0) = 0) ∧
    ¬ (∀ᵐ ω ∂P, Monotone fun t => X t ω) ∧ ¬ (∀ᵐ ω ∂P, Antitone fun t => X t ω)

/-- **The Laplace exponent of a triple.** For real `γ`, `σ`, a measure `ν` on `ℝ` and a real `λ`,
`ψ(λ) = γ λ + σ² λ² / 2 + ∫_{(-∞, 0)} (e^{λx} - 1 - λx 𝟙_{|x| ≤ 1}) ν(dx)`, the characteristic
exponent of `IsLevyKhintchinTriple` evaluated at `t = -iλ` when `ν (0, ∞) = 0`. The integral is a
Bochner integral, `0` when the integrand is not integrable.

Source: [A. Kuznetsov, A. E. Kyprianou and V. Rivero, *The theory of scale functions for
spectrally negative Lévy processes* (§1.1, (1.2) and (1.3))][kuznetsov2011scale], written with
the drift and truncation of `IsLevyKhintchinTriple`. -/
noncomputable def laplaceExponentOfTriple (γ σ : ℝ) (ν : Measure ℝ) (l : ℝ) : ℝ :=
  γ * l + σ ^ 2 / 2 * l ^ 2 +
    ∫ x in Set.Iio 0,
      (Real.exp (l * x) - 1 - Set.indicator {y : ℝ | |y| ≤ 1} (fun y => l * y) x) ∂ν

open Classical in
/-- **The Laplace exponent of a process.** For a probability measure `P` and a process `X` whose
time-one law has a Lévy–Khintchin triple `(γ, σ, ν)` (`IsLevyKhintchinTriple`), the Laplace
exponent `laplaceExponentOfTriple γ σ ν` of that triple; `0` when the law has none. A
Lévy–Khintchin triple is unique when it exists
(`LevyKhintchinUniqueness.levyKhintchin_triple_unique`), so the value does not depend on the
triple chosen.

Source: [A. Kuznetsov, A. E. Kyprianou and V. Rivero, *The theory of scale functions for
spectrally negative Lévy processes* (§1.1, (1.2) and (1.3))][kuznetsov2011scale]. -/
noncomputable def laplaceExponent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (l : ℝ) : ℝ :=
  if h : ∃ p : ℝ × ℝ × Measure ℝ, IsLevyKhintchinTriple (P.map (X 1)) p.1 p.2.1 p.2.2 then
    laplaceExponentOfTriple h.choose.1 h.choose.2.1 h.choose.2.2 l
  else 0

/-- **Right inverse of the Laplace exponent.** For a real function `ψ` and a real `q`,
`Φ(q) = sup {λ ≥ 0 : ψ(λ) = q}`, as a real supremum (`0` for an empty or unbounded set).

Source: [A. Kuznetsov, A. E. Kyprianou and V. Rivero, *The theory of scale functions for
spectrally negative Lévy processes* (§1.1)][kuznetsov2011scale]. -/
noncomputable def laplaceExponentRightInverse (ψ : ℝ → ℝ) (q : ℝ) : ℝ :=
  sSup {l : ℝ | 0 ≤ l ∧ ψ l = q}

end MathlibExt.Probability.SpectrallyNegativeLevy
