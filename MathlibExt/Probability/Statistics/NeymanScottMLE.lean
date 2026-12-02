/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.NeymanScott
public import MathlibExt.Probability.Statistics.NeymanScottConsistency

import Mathlib.Tactic.Ring

/-! # The Neyman–Scott joint variance estimate and the difference-based estimate -/

@[expose] public section

namespace MathlibExt.Probability.Statistics.NeymanScott

open WantedExt.Probability.Statistics.NeymanScottWanted (mleVariance)

/-- For any finite paired sample, the joint likelihood variance formula is half the
corresponding difference-based variance estimate. For the empty sample both formulas are zero
by totalized division. -/
theorem mleVariance_eq_conditionalVariance_div_two {n : ℕ} (y : Fin n → Fin 2 → ℝ) :
    mleVariance y = conditionalVariance y / 2 := by
  rw [mleVariance, conditionalVariance, div_div]
  congr 1
  ring

end MathlibExt.Probability.Statistics.NeymanScott
