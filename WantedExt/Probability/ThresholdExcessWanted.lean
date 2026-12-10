/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.HellySelection

open ProbabilityTheory

namespace WantedExt.Probability.ThresholdExcess

/-- **Exact law of threshold excesses.** For a real CDF `F` and a threshold `u` with
`F u < 1`, the CDF of the excess
`X - u` conditional on `X > u` is zero for `y < 0` and equals
`(F (u + y) - F u) / (1 - F u)` for `y ≥ 0`. Here `X` is the identity random
variable on `ℝ` with law `F.measure`; conditional event masses are converted to `ℝ`
using `ENNReal.toReal`.

Definition 5.13 displays the quotient for `0 ≤ y < x_F − u`, where `x_F` is the
right endpoint. This statement gives the CDF on all of `ℝ`, including zero below
zero and one at or above a finite upper endpoint.

Source: QRM Tutorial, *Extreme value theory*, §5.2.1, Definition 5.13
([exact excess law][source]).

[source]: https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24 -/
public theorem_wanted thresholdExcessCdf (F : StieltjesFunction ℝ)
    (hF : IsDistributionFunction F) (u : ℝ) (hu : F u < 1) (y : ℝ) :
    (cond F.measure (Set.Ioi u) {x : ℝ | x - u ≤ y}).toReal =
      if y < 0 then 0 else (F (u + y) - F u) / (1 - F u)

end WantedExt.Probability.ThresholdExcess
