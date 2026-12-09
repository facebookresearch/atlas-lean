/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Economics.PoissonTechniqueMaximumWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Efficiency of the best of a Poisson number of techniques.** On a probability space,
let `N` have the Poisson law of mean `M > 0`, and let the nonnegative random variables
`X k` be mutually independent, independent of `N` as an entire sequence, and have a common
probability law `ν` with distribution function `G`. Then for every real `q ≥ 0`,
`Pr(Xstar ≤ q) = exp(-M * (1 - G(q)))`, where `Xstar` is the maximum of the first `N` samples.

The laws include almost-everywhere measurability. The samples take values in `ℝ≥0`;
`G` is the CDF of their law mapped to `ℝ`. Lean's `X k` represents the page's `X_{k+1}`.
The finite supremum over `Finset.range (N ω)` is zero when `N ω = 0`.

Source: E. Oberfield, "A theory of input–output architecture", Econometrica 86(2):559–589,
2018, https://doi.org/10.3982/ECTA10731, Section 3, equations (11)–(12), pp. 572–573. -/
theorem_wanted poissonTechniqueMaximum_cdf
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℝ≥0) (hM : 0 < M) (N : Ω → ℕ) (X : ℕ → Ω → ℝ≥0)
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (G : ℝ → ℝ)
    (hN : HasLaw N (poissonMeasure M) μ)
    (hX : ∀ k : ℕ, HasLaw (X k) ν μ)
    (hG : ∀ q : ℝ, G q = cdf (ν.map (fun x : ℝ≥0 => (x : ℝ))) q)
    (h_indep : iIndepFun X μ)
    (hN_indep : IndepFun N (fun ω k => X k ω) μ) :
    let Xstar : Ω → ℝ≥0 := fun ω => (Finset.range (N ω)).sup (fun k => X k ω)
    ∀ q : ℝ, 0 ≤ q →
      μ.real {ω | (Xstar ω : ℝ) ≤ q} = Real.exp (-(M : ℝ) * (1 - G q))

end WantedExt.Economics.PoissonTechniqueMaximumWanted
