/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddsRatio

/-!
# Tests for the totalized odds ratio

* With a zero off-diagonal cell, the totalized division gives odds ratio zero.
-/

@[expose] public section

open ProbabilityTheory

/-- With a zero off-diagonal cell, the totalized odds ratio is zero. -/
example : oddsRatio ![![1, 1], ![0, 1]] = 0 := by
  simp [oddsRatio]
