/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.UpperTailThreshold

/-!
# Tests for upper-tail thresholds of a count law
-/

namespace ProbabilityTheory

open MeasureTheory
open scoped unitInterval

/-- At level zero the threshold of a binomial null is the number of trials: no smaller count has
an empty-mass upper tail unless the law is degenerate, and the guarantee still holds. -/
example (n : ℕ) (p : I) :
    (binomial n p).real {k | upperThreshold (binomial n p) 0 < k} ≤ 0 :=
  binomial_measureReal_gt_upperThreshold_le n p le_rfl

/-- The threshold never exceeds the number of trials. -/
example (n : ℕ) (p : I) : upperThreshold (binomial n p) (1 / 2) ≤ n :=
  binomial_upperThreshold_le n p (by norm_num)

/-- With no trials the count is always zero, so even the tail above zero is empty. -/
example (p : I) : (binomial 0 p).real {k | 0 < k} = 0 :=
  binomial_measureReal_gt_trials 0 p

end ProbabilityTheory
