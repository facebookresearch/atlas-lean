/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.HellySelection
public import Mathlib.Probability.CDF
public import Mathlib.Data.PNat.Basic

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace WantedExt.Probability

/-- The maximum domain of attraction of a nondegenerate cumulative distribution function
`H` on `ℝ` consists exactly of the cumulative distribution functions `F` for which there
are real sequences `a`, `b`, indexed by positive integers, with `a n > 0` for every `n`,
such that `F (b n + a n * x) ^ n` tends to `H x` at every continuity point `x` of `H`.
Nondegeneracy means that `H` is not the CDF of any Dirac probability measure.

Sources: QRM Tutorial, *Extreme value theory*, §5.1.1, Definition 5.1;
Richard A. Davis, *Extreme Value Theory in Time Series Analysis* (2008), slide 14.

* https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=4
* https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=7 -/
public def_wanted maximumDomainOfAttraction (H : StieltjesFunction ℝ)
    (hH : IsDistributionFunction H)
    (hH_nondegenerate : ∀ c : ℝ, H ≠ cdf (Measure.dirac c)) :
    {D : Set (StieltjesFunction ℝ) //
      ∀ F : StieltjesFunction ℝ, F ∈ D ↔
        IsDistributionFunction F ∧
        ∃ a b : ℕ+ → ℝ, (∀ n, 0 < a n) ∧
          ∀ x : ℝ, ContinuousAt (↑H) x →
            Tendsto (fun n : ℕ+ => F (b n + a n * x) ^ (n : ℕ)) atTop (𝓝 (H x))}

end WantedExt.Probability
