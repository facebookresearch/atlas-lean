/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Interval.Set.Basic
public import PhyslibExt.Engineering.Process.Drying
public import MathlibExt.Probability.Statistics.SampleCorrelation

namespace WantedExt.Chemistry.FoodCompositionSpecification

/-- **Simple acceptance of a moisture reading.** For real tolerance limits
$0 \le T_L \le T_U \le 100$, the requested predicate accepts a reported value $y$
if and only if $T_L \le y \land y \le T_U$. Both limits are included; $y$ and the
limits are expressed as wet-basis moisture percentages.

Source: JCGM 106:2012, §3.3.5 Note 1 and §8.2.1, specialized here to a
two-sided wet-basis moisture specification. -/
def_wanted simple_acceptance (T_L T_U : ℝ)
    (h_lower : 0 ≤ T_L) (h_order : T_L ≤ T_U) (h_upper : T_U ≤ 100) :
    {accept : ℝ → Prop // ∀ y : ℝ, accept y ↔ y ∈ Set.Icc T_L T_U}

end WantedExt.Chemistry.FoodCompositionSpecification
