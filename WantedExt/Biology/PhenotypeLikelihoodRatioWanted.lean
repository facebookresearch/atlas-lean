/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Diagnostics.BinaryObservation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Finset.Max
public import Domains.Biology.PhenotypeLikelihoodRatio

@[expose] public section

namespace WantedExt.Biology.PhenotypeLikelihoodRatioWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.Diagnostics.BinaryObservation

/-- The ranking score in closed form: for all real `p`, `a`, `b`,
`rankingScore p a b = p * a / (p * a + (1 - p) * b)` (with `x / 0 = 0`). -/
theorem rankingScore_eq (p a b : ℝ) :
    rankingScore p a b = p * a / (p * a + (1 - p) * b) := by
  simpa only [rankingScore, sub_sub_cancel] using ppv_eq (p, a, 1 - b)

end WantedExt.Biology.PhenotypeLikelihoodRatioWanted
