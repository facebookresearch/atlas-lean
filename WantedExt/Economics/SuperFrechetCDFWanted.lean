/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.SuperFrechet
public import Mathlib.Data.Set.Function

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace ProbabilityTheory

/-- **Distribution functions of super-Fréchet laws.** Let `μ ∈ superFrechetClass` and
`F = cdf μ`. Then `0 < F x < 1` for every `x > 0`. The function
`g x = 1 / (-Real.log (F x))` is strictly increasing and concave on `(0, ∞)` and tends to
zero as `x` tends to zero through positive values. For every defining representation of
`μ` as the law of `f(Y)`, where `Y` has the Fréchet law and `f` satisfies the conditions in
`superFrechetClass`, `g x` equals the inverse of the restriction of `f` to `[0, ∞)` for
all `x > 0`; this inverse is expressed by `Function.invFunOn f (Set.Ici 0)`.

Source: Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of
heavy-tailed distributions", ASTIN Bulletin (2026), Section 4, the characterization after
Definition 4 used in the proof of Theorem 2, https://doi.org/10.1017/asb.2025.10053. -/
theorem_wanted superFrechetClass_cdf {μ : Measure ℝ} (hμ : μ ∈ superFrechetClass) :
    let g : ℝ → ℝ := fun x => 1 / (-Real.log (cdf μ x))
    (∀ x : ℝ, 0 < x → 0 < cdf μ x ∧ cdf μ x < 1) ∧
      (∀ (ν : Measure ℝ) (f : ℝ → ℝ),
        IsProbabilityMeasure ν →
        (∀ x : ℝ, 0 < x → cdf ν x = Real.exp (-1 / x)) →
        (∀ x : ℝ, x ≤ 0 → cdf ν x = 0) →
        StrictMonoOn f (Set.Ici 0) →
        ConvexOn ℝ (Set.Ici 0) f →
        (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) →
        f 0 = 0 →
        HasLaw f μ ν →
        ∀ x : ℝ, 0 < x → g x = Function.invFunOn f (Set.Ici 0) x) ∧
      StrictMonoOn g (Set.Ioi 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) g ∧
      Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)

end ProbabilityTheory
