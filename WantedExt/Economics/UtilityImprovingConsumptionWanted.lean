/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum

@[expose] public section

namespace MathlibExt.Economics.UtilityImprovingConsumptionWanted

open MathlibExt.DiscountedSum
open scoped ContDiff

/-- **A utility-improving consumption stream costs more.** Let `u : ℝ → ℝ` be
nondecreasing, smooth (`C∞`), and strictly concave on `[0, ∞)`, let `0 < δ < 1`,
and let constant consumption satisfy `c > 0`. A bounded nonnegative consumption
stream from date `t` that differs from `c` at some date and gives at least the
discounted utility of constant consumption has strictly greater discounted cost.

Dates are natural numbers; the tail is reindexed by `n = s - t`, so its consumption
is `consumption (t + n)` and its discount weight is `δ ^ n`. Both comparisons use
`discountedValue`, the real infinite sum. Boundedness and smoothness on the
nonnegative half-line ensure that the discounted series are summable.

Source: D. Mookherjee and D. Ray, "Persistent inequality", Review of Economic
Studies 70(2):369–393 (2003), https://doi.org/10.1111/1467-937X.00248, typeset
journal article, Appendix, Lemma 3, used in the proof of Proposition 6. -/
theorem_wanted utilityImprovingConsumption_costs_more
    (u : ℝ → ℝ) (δ c : ℝ) (consumption : ℕ → ℝ) (t : ℕ)
    (hu_increasing : MonotoneOn u (Set.Ici 0))
    (hu_smooth : ContDiffOn ℝ ∞ u (Set.Ici 0))
    (hu_strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u)
    (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1) (hc_pos : 0 < c)
    (hconsumption_nonneg : ∀ n : ℕ, 0 ≤ consumption (t + n))
    (hconsumption_bounded : ∃ M : ℝ, ∀ n : ℕ, consumption (t + n) ≤ M)
    (hconsumption_differs : ∃ n : ℕ, consumption (t + n) ≠ c)
    (hutility : discountedValue δ (fun _ => u c) ≤
      discountedValue δ (fun n => u (consumption (t + n)))) :
    discountedValue δ (fun _ => c) <
      discountedValue δ (fun n => consumption (t + n))

end MathlibExt.Economics.UtilityImprovingConsumptionWanted
