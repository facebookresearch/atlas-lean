/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.Process.PoissonProcess

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- **Inhomogeneous Poisson process by deterministic time change.** Let `N` be a rate-one
Poisson process and let `intensity : ℝ → ℝ` be nonnegative on `[0, ∞)` and locally integrable there,
expressed by interval integrability on every finite interval `[0, t]`. Set
`Λ(t) = ∫₀ᵗ intensity(u) du` and `M t = N (Λ t)`. Then `M` starts at zero almost surely, almost
every entire path is nondecreasing, its consecutive increments are independent, and for
`0 ≤ s ≤ t` its increment has Poisson law of parameter `Λ(t) - Λ(s)`.
Times and cumulative intensities are in `ℝ≥0`; the subtype value of `Λ` is the real integral.
Increments use natural subtraction, which agrees with counting increments along monotone paths.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press
(2018), [author version of 21 August 2017](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf),
§7.1, Proposition 7.3, equations (7.5)–(7.6), and Theorem 5.1, applied to the locally finite measure
`intensity(u) du`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4, for
homogeneous Poisson counts. -/
theorem_wanted IsPoissonProcess.timeChange
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
    (hN : IsPoissonProcess N 1 P) (intensity : ℝ → ℝ)
    (h_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ intensity u)
    (h_int : ∀ t : ℝ≥0, IntervalIntegrable intensity volume 0 (t : ℝ)) :
    let Λ : ℝ≥0 → ℝ≥0 := fun t ↦
      ⟨∫ u in (0 : ℝ)..(t : ℝ), intensity u,
        intervalIntegral.integral_nonneg t.property (fun u hu ↦ h_nonneg u hu.1)⟩
    let M : ℝ≥0 → Ω → ℕ := fun t ↦ N (Λ t)
    (∀ᵐ ω ∂P, M 0 ω = 0) ∧
    (∀ᵐ ω ∂P, Monotone fun t ↦ M t ω) ∧
    HasIndepIncrements M P ∧
    ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω ↦ M t ω - M s ω) (poissonMeasure (Λ t - Λ s)) P

end ProbabilityTheory
