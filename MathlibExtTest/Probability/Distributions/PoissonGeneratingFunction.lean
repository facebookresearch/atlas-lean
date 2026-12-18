/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.PoissonGeneratingFunction

open MathlibExt.Probability ProbabilityTheory

-- The integral formula also covers negative arguments outside the usual probability interval.
example : pgf id (poissonMeasure 2) (-2) = Real.exp (-6) := by
  rw [pgf_poissonMeasure]
  norm_num
