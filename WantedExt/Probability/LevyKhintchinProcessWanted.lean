/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.LevyKhintchin
public import MathlibExt.Probability.LevyProcess

/-!
# Wanted: Lévy–Khintchin formula for a Lévy process
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathlibExt.Probability.LevyKhintchinProcessWanted

/-- **Lévy–Khintchin formula for a Lévy process.** Let `P` be a probability measure and `F` a
complete, right-continuous filtration. If `X` belongs to `levyProcess P F hcomplete hright`,
then the law of `X 1` is infinitely divisible. For every continuous characteristic exponent
`κ : ℝ → ℂ` with `κ 0 = 0` and `charFun (P.map (X 1)) θ = Complex.exp (κ θ)` for all real `θ`,
we have `charFun (P.map (X t)) θ = Complex.exp ((t : ℝ) * κ θ)` for every nonnegative time
`t : ℝ≥0` and every real `θ`. Adaptedness in `levyProcess` makes each `X t` measurable, so these
characteristic functions are the expectations of `exp (i θ X_t)` under `P`.

The exponent is specified by continuity, normalization and its time-one identity; the
real-line Lévy–Khintchin representation is `MetaMathlibExt.levy_Khintchin`. The sign convention
here is `κ = -Ψ` in the source's notation.

Source: A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for
spectrally negative Lévy processes", arXiv:1104.1280v1 (2011),
https://arxiv.org/abs/1104.1280v1, §1.1, the definition of the characteristic exponent
`E(exp(i θ X_t)) = exp(-t Ψ(θ))` and the Lévy–Khintchine formula (1.1). -/
theorem_wanted levy_Khintchin_process {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (hcomplete : F.IsComplete P) (hright : F.IsRightContinuous)
    (X : ℝ≥0 → Ω → ℝ) (hX : X ∈ levyProcess P F hcomplete hright) :
    (P.map (X 1)).IsInfinitelyDivisible ∧
      ∀ (κ : ℝ → ℂ), Continuous κ → κ 0 = 0 →
        (∀ θ : ℝ, charFun (P.map (X 1)) θ = Complex.exp (κ θ)) →
        ∀ (t : ℝ≥0) (θ : ℝ),
          charFun (P.map (X t)) θ = Complex.exp (((t : ℝ) : ℂ) * κ θ)

end MathlibExt.Probability.LevyKhintchinProcessWanted
