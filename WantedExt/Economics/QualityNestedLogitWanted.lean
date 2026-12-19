/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Trade.QualityNestedLogit

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Economics.QualityNestedLogitWanted

open Economics.QualityNestedLogit

/-- **Nested-logit choice probabilities.**
Let `J` be a finite set of varieties with qualities `quality : J → ℝ`, and let the tastes `ε`
have the generalized extreme value distribution `μ` of `IsGEV quality θ`, so that
`θ q ∈ (0, 1)` for every quality level `q`. Then for all prices `p`, every income `y` and every
variety `j`, the fraction of individuals with income `y` whose utility
`(y - p j) * quality j + ε j` from `j` strictly exceeds their utility from every other variety
is the nested-logit share `ρ_j(y) = ρ_{j|q} * ρ_q(y)` of `varietyShare`, for the quality `q`
of `j`.

Source: P. Fajgelbaum, G. M. Grossman and E. Helpman, “Income distribution, product quality,
and international trade”, Journal of Political Economy 119(4):721–765 (2011),
https://doi.org/10.1086/662628, Section II.A, (2)–(4), pp. 728–729, where the formula is
attributed to “the calculations in McFadden (1978) and elsewhere”. -/
public theorem_wanted nested_logit_choice_probability
    {J : Type*} [Fintype J] [DecidableEq J] (quality : J → ℝ) (θ : ℝ → ℝ)
    (μ : Measure (J → ℝ)) (hμ : IsGEV quality θ μ) (p : J → ℝ) (y : ℝ) (j : J) :
    choiceProbability μ quality p y j = ENNReal.ofReal (varietyShare quality θ p y j)

end WantedExt.Economics.QualityNestedLogitWanted
